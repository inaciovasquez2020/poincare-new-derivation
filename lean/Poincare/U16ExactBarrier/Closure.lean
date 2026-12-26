namespace U16

abbrev VS := Nat → Prop          -- vertex set
abbrev Cx := VS → Prop           -- facet set

def q4 (p q r s : Nat) : VS := fun w => w = p ∨ w = q ∨ w = r ∨ w = s
def D4 (p q r s : Nat) : Prop := p≠q ∧ p≠r ∧ p≠s ∧ q≠r ∧ q≠s ∧ r≠s
def D5 (p q r s t : Nat) : Prop := D4 p q r s ∧ p≠t ∧ q≠t ∧ r≠t ∧ s≠t
def IsTet (f : VS) : Prop := ∃ p q r s, D4 p q r s ∧ f = q4 p q r s
def swap (f : VS) (z x : Nat) : VS := fun w => (f w ∧ w ≠ z) ∨ w = x

def repl (K R A : Cx) : Cx := fun f => (K f ∧ ¬ R f) ∨ A f
def one (a : VS) : Cx := fun f => f = a
def two (a b : VS) : Cx := fun f => f = a ∨ f = b
def three (a b c : VS) : Cx := fun f => f = a ∨ f = b ∨ f = c
def cone (a : VS) (x : Nat) : Cx := fun f => ∃ z, a z ∧ f = swap a z x
def cone2 (a b : VS) (x : Nat) : Cx :=
  fun f => ∃ z, a z ∧ b z ∧ (f = swap a z x ∨ f = swap b z x)
def C1 (B : Cx) (a : VS) (x : Nat) : Cx := repl B (one a) (cone a x)
def C2 (B : Cx) (a b : VS) (x : Nat) : Cx := repl B (two a b) (cone2 a b x)
def Adj (a b : VS) : Prop :=
  ∃ p q r d e, D5 p q r d e ∧ a = q4 p q r d ∧ b = q4 p q r e

def Four (K : Cx) (u w : Nat) : Prop :=
  ∃ f g h i : VS, (f≠g ∧ f≠h ∧ f≠i ∧ g≠h ∧ g≠i ∧ h≠i) ∧
    (K f ∧ f u ∧ f w) ∧ (K g ∧ g u ∧ g w) ∧ (K h ∧ h u ∧ h w) ∧ (K i ∧ i u ∧ i w)

/-- Everything the proof needs to know about the original complex. -/
structure Base (B : Cx) (V : VS) : Prop where
  tet  : ∀ f, B f → IsTet f
  supp : ∀ f v, B f → f v → V v
  four : ∀ u w, V u → V w → u ≠ w → Four B u w
  cover : ∀ v, V v → ∃ f, B f ∧ f v

def M41 (K K' : Cx) : Prop :=
  ∃ σ v, IsTet σ ∧ ¬ σ v ∧ (∀ f, cone σ v f → K f) ∧ (∀ f, K f → f v → cone σ v f)
    ∧ ¬ K σ ∧ K' = repl K (cone σ v) (one σ)

def M23 (K K' : Cx) : Prop :=
  ∃ p q r s t, D5 p q r s t ∧ K (q4 p q r s) ∧ K (q4 p q r t) ∧
    (∀ f, K f → f s → f t → False) ∧
    K' = repl K (two (q4 p q r s) (q4 p q r t))
                (three (q4 s t p q) (q4 s t q r) (q4 s t p r))

def M32 (K K' : Cx) : Prop :=
  ∃ p q r s t, D5 p q r s t ∧
    (∀ f, three (q4 s t p q) (q4 s t q r) (q4 s t p r) f → K f) ∧
    (∀ f, K f → f s → f t → three (q4 s t p q) (q4 s t q r) (q4 s t p r) f) ∧
    (∀ f, K f → f p → f q → f r → False) ∧
    K' = repl K (three (q4 s t p q) (q4 s t q r) (q4 s t p r))
                (two (q4 p q r s) (q4 p q r t))

inductive Kind | m14 | m23 | m32 | m41
def Move : Kind → Cx → Cx → Prop
  | .m14, K, K' => M41 K' K
  | .m23, K, K' => M23 K K'
  | .m32, K, K' => M32 K K'
  | .m41, K, K' => M41 K K'
def delta : Kind → Int
  | .m14 => 8 | .m23 => 4 | .m32 => -4 | .m41 => -8

def Inv (B : Cx) (V : VS) (K : Cx) (d : Int) : Prop :=
  (K = B ∧ d = 352) ∨
  (∃ a x, B a ∧ ¬ V x ∧ K = C1 B a x ∧ d = 360) ∨
  (∃ a b x, B a ∧ B b ∧ Adj a b ∧ ¬ V x ∧ K = C2 B a b x ∧ d = 364)

/- ---------------- set extensionality helpers ---------------- -/
theorem vs_ext {f g : VS} (h : ∀ w, f w ↔ g w) : f = g := funext fun w => propext (h w)
theorem cx_ext {K L : Cx} (h : ∀ f, K f ↔ L f) : K = L := funext fun f => propext (h f)
theorem vs_ne {f g : VS} (w : Nat) (hf : f w) (hg : ¬ g w) : f ≠ g := fun e => hg (e ▸ hf)

/- ---------------- move14 inversion ---------------- -/
/-- Undo a replacement. Needs: R was present, A was absent. -/
theorem repl_inverse {K R A : Cx} (hR : ∀ f, R f → K f) (hA : ∀ f, A f → ¬ K f) :
    repl (repl K R A) A R = K := by
  apply cx_ext; intro f
  have h1 := hR f; have h2 := hA f
  by_cases r : R f <;> by_cases a : A f <;> simp_all [repl]

theorem move14_forward {K K' : Cx} (h : M41 K' K) :
    ∃ σ x, IsTet σ ∧ K σ ∧ (∀ f, K f → ¬ f x) ∧ K' = C1 K σ x := by
  obtain ⟨σ, v, ht, hv, hc, hstar, hσ, rfl⟩ := h
  refine ⟨σ, v, ht, Or.inr rfl, ?_, ?_⟩
  · intro f hf hfv
    rcases hf with ⟨hk, hn⟩ | he
    · exact hn (hstar f hk hfv)
    · cases he; exact hv hfv
  · symm
    exact repl_inverse hc (fun f hf hk => hσ (by cases hf; exact hk))

/- ---------------- incidence transport ---------------- -/
theorem not_four {K : Cx} {u w : Nat} (g1 g2 g3 : VS)
    (h : ∀ f, K f → f u → f w → f = g1 ∨ f = g2 ∨ f = g3) : ¬ Four K u w := by
  rintro ⟨a, b, c, d, ⟨n1,n2,n3,n4,n5,n6⟩, ha, hb, hc, hd⟩
  rcases h a ha.1 ha.2.1 ha.2.2 with x | x | x <;>
  rcases h b hb.1 hb.2.1 hb.2.2 with y | y | y <;>
  rcases h c hc.1 hc.2.1 hc.2.2 with z | z | z <;>
  rcases h d hd.1 hd.2.1 hd.2.2 with t | t | t <;>
  subst x y z t <;> contradiction

theorem four_map {B K : Cx} {u w : Nat} (φ : VS → VS)
    (hm : ∀ f, B f → f u → f w → K (φ f) ∧ φ f u ∧ φ f w)
    (hi : ∀ f g, B f → B g → φ f = φ g → f = g)
    (h : Four B u w) : Four K u w := by
  obtain ⟨a, b, c, d, ⟨n1,n2,n3,n4,n5,n6⟩, ha, hb, hc, hd⟩ := h
  refine ⟨φ a, φ b, φ c, φ d, ⟨?_,?_,?_,?_,?_,?_⟩, hm a ha.1 ha.2.1 ha.2.2,
    hm b hb.1 hb.2.1 hb.2.2, hm c hc.1 hc.2.1 hc.2.2, hm d hd.1 hd.2.1 hd.2.2⟩
  · exact fun e => n1 (hi _ _ ha.1 hb.1 e)
  · exact fun e => n2 (hi _ _ ha.1 hc.1 e)
  · exact fun e => n3 (hi _ _ ha.1 hd.1 e)
  · exact fun e => n4 (hi _ _ hb.1 hc.1 e)
  · exact fun e => n5 (hi _ _ hb.1 hd.1 e)
  · exact fun e => n6 (hi _ _ hc.1 hd.1 e)

theorem swap_inj {f g : VS} {z x : Nat} (hf : ¬ f x) (hg : ¬ g x) (fz : f z) (gz : g z)
    (e : swap f z x = swap g z x) : f = g := by
  apply vs_ext; intro w
  have := congrFun e w
  simp only [swap, eq_iff_iff] at this
  by_cases h1 : w = x
  · subst h1; exact iff_of_false hf hg
  by_cases h2 : w = z
  · subst h2; exact iff_of_true fz gz
  simpa [h1, h2] using this

/-- one third vertex of a triangle avoids any two given vertices -/
theorem avoid {p q r : Nat} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (u w : Nat) :
    ∃ z, (z = p ∨ z = q ∨ z = r) ∧ z ≠ u ∧ z ≠ w := by
  by_cases h1 : p ≠ u ∧ p ≠ w
  · exact ⟨p, Or.inl rfl, h1⟩
  by_cases h2 : q ≠ u ∧ q ≠ w
  · exact ⟨q, Or.inr (Or.inl rfl), h2⟩
  exact ⟨r, Or.inr (Or.inr rfl), by omega, by omega⟩

variable {B : Cx} {V : VS}

theorem nx (hB : Base B V) {x} (hx : ¬ V x) {f} (hf : B f) : ¬ f x :=
  fun h => hx (hB.supp f x hf h)

theorem four_C1 (hB : Base B V) {a x u w} (ha : B a) (hx : ¬ V x)
    (hu : V u) (hw : V w) (huw : u ≠ w) : Four (C1 B a x) u w := by
  classical
  obtain ⟨p, q, r, s, ⟨h1,h2,h3,h4,h5,h6⟩, e⟩ := hB.tet a ha
  obtain ⟨z, hz, zu, zw⟩ := avoid h1 h2 h4 u w
  have az : a z := by rw [e]; rcases hz with h|h|h <;> simp [q4, h]
  let φ : VS → VS := fun f => if f = a then swap a z x else f
  refine four_map φ ?_ ?_ (hB.four u w hu hw huw)
  · intro f hf fu fw
    by_cases h : f = a
    · subst h
      simp only [φ, if_true]
      exact ⟨Or.inr ⟨z, az, rfl⟩, Or.inl ⟨fu, fun k => zu k.symm⟩, Or.inl ⟨fw, fun k => zw k.symm⟩⟩
    · simp only [φ, if_neg h]; exact ⟨Or.inl ⟨hf, h⟩, fu, fw⟩
  · intro f g hf hg he
    have sx : swap a z x x := Or.inr rfl
    by_cases h : f = a <;> by_cases k : g = a <;> simp only [φ, h, k, if_true, if_false] at he
    · rw [h, k]
    · exact absurd (he ▸ sx) (nx hB hx hg)
    · exact absurd (he ▸ sx) (nx hB hx hf)
    · exact he

theorem four_C2 (hB : Base B V) {a b x u w} (ha : B a) (hb : B b) (hab : Adj a b)
    (hx : ¬ V x) (hu : V u) (hw : V w) (huw : u ≠ w) : Four (C2 B a b x) u w := by
  classical
  obtain ⟨p, q, r, d, e, ⟨⟨h1,h2,h3,h4,h5,h6⟩,h7,h8,h9,h10⟩, ea, eb⟩ := hab
  obtain ⟨z, hz, zu, zw⟩ := avoid h1 h2 h4 u w
  have az : a z := by rw [ea]; rcases hz with h|h|h <;> simp [q4, h]
  have bz : b z := by rw [eb]; rcases hz with h|h|h <;> simp [q4, h]
  have ne : a ≠ b := by
    rw [ea, eb]; refine vs_ne d (by simp [q4]) ?_
    simp [q4]; omega
  let φ : VS → VS := fun f => if f = a ∨ f = b then swap f z x else f
  have fz : ∀ f, f = a ∨ f = b → f z := by
    rintro f (rfl|rfl) <;> assumption
  refine four_map φ ?_ ?_ (hB.four u w hu hw huw)
  · intro f hf fu fw
    by_cases h : f = a ∨ f = b
    · simp only [φ, if_pos h]
      refine ⟨Or.inr ⟨z, az, bz, ?_⟩, Or.inl ⟨fu, fun k => zu k.symm⟩,
        Or.inl ⟨fw, fun k => zw k.symm⟩⟩
      rcases h with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · simp only [φ, if_neg h]; exact ⟨Or.inl ⟨hf, h⟩, fu, fw⟩
  · intro f g hf hg he
    have sx : ∀ f : VS, swap f z x x := fun _ => Or.inr rfl
    by_cases h : f = a ∨ f = b <;> by_cases k : g = a ∨ g = b <;>
      simp only [φ, h, k, if_true, if_false] at he
    · exact swap_inj (nx hB hx hf) (nx hB hx hg) (fz f h) (fz g k) he
    · exact absurd (he ▸ sx f) (nx hB hx hg)
    · exact absurd (he ▸ sx g) (nx hB hx hf)
    · exact he

/- ---------------- vertex-removal (4-1) obstruction ---------------- -/
/-- A removable vertex has edge degree exactly 3 to every vertex of σ. -/
theorem cone_not_four {K : Cx} {σ : VS} {v w : Nat} (ht : IsTet σ) (hv : ¬ σ v)
    (hstar : ∀ f, K f → f v → cone σ v f) (hw : σ w) : ¬ Four K v w := by
  obtain ⟨p, q, r, s, _, rfl⟩ := ht
  have key : ∀ f, K f → f v → f w →
      ∃ z, q4 p q r s z ∧ z ≠ w ∧ f = swap (q4 p q r s) z v := by
    intro f hf fv fw
    obtain ⟨z, hz, e⟩ := hstar f hf fv
    refine ⟨z, hz, ?_, e⟩
    intro h; subst h; rw [e] at fw
    rcases fw with ⟨_, n⟩ | k
    · exact n rfl
    · subst k; exact hv hw
  have pick : ∀ a b c : Nat, (∀ z, q4 p q r s z → z ≠ w → z = a ∨ z = b ∨ z = c) →
      ¬ Four K v w := by
    intro a b c h
    refine not_four (swap (q4 p q r s) a v) (swap (q4 p q r s) b v) (swap (q4 p q r s) c v) ?_
    intro f hf fv fw
    obtain ⟨z, hz, zw, e⟩ := key f hf fv fw
    rcases h z hz zw with h|h|h <;> subst h
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)
  rcases hw with h|h|h|h <;> subst h
  · exact pick q r s (fun z hz n => by rcases hz with h|h|h|h <;> simp [h] at n ⊢)
  · exact pick p r s (fun z hz n => by rcases hz with h|h|h|h <;> simp [h] at n ⊢)
  · exact pick p q s (fun z hz n => by rcases hz with h|h|h|h <;> simp [h] at n ⊢)
  · exact pick p q r (fun z hz n => by rcases hz with h|h|h|h <;> simp [h] at n ⊢)

/-- In a 4-1 move at v: any w in σ is a vertex of K, other than v. -/
theorem sigma_vertex {K : Cx} {σ : VS} {v w : Nat} (ht : IsTet σ) (hv : ¬ σ v)
    (hc : ∀ f, cone σ v f → K f) (hw : σ w) : (∃ f, K f ∧ f w ∧ f v) ∧ v ≠ w := by
  have ne : v ≠ w := fun h => hv (h ▸ hw)
  obtain ⟨p, q, r, s, ⟨h1,h2,h3,h4,h5,h6⟩, e⟩ := ht
  have : ∃ z, σ z ∧ z ≠ w := by
    by_cases h : p = w
    · exact ⟨q, by rw [e]; simp [q4], by omega⟩
    · exact ⟨p, by rw [e]; simp [q4], h⟩
  obtain ⟨z, hz, zw⟩ := this
  exact ⟨⟨swap σ z v, hc _ ⟨z, hz, rfl⟩, Or.inl ⟨hw, fun k => zw k.symm⟩, Or.inr rfl⟩, ne⟩

/-- No 4-1 at an original vertex, in any K that keeps the original edge degrees. -/
theorem no41_old (hB : Base B V) {K : Cx} {x : Nat} {σ : VS} {v : Nat}
    (old : ∀ f w, K f → f w → w ≠ x → V w)
    (keep : ∀ u w, V u → V w → u ≠ w → Four K u w)
    (ht : IsTet σ) (hv : ¬ σ v) (hc : ∀ f, cone σ v f → K f)
    (hstar : ∀ f, K f → f v → cone σ v f) (hvx : v ≠ x) : False := by
  have : ∃ w, σ w ∧ w ≠ x := by
    obtain ⟨p, q, r, s, ⟨h1,_⟩, e⟩ := ht
    by_cases h : p = x
    · exact ⟨q, by rw [e]; simp [q4], by omega⟩
    · exact ⟨p, by rw [e]; simp [q4], h⟩
  obtain ⟨w, hw, wx⟩ := this
  obtain ⟨⟨f, hf, fw, fv⟩, ne⟩ := sigma_vertex ht hv hc hw
  exact cone_not_four ht hv hstar hw (keep v w (old f v hf fv hvx) (old f w hf fw wx) ne)

theorem old_C1 (hB : Base B V) {a x} (ha : B a) :
    ∀ f w, C1 B a x f → f w → w ≠ x → V w := by
  intro f w hf fw wx
  rcases hf with ⟨hf, _⟩ | ⟨z, _, rfl⟩
  · exact hB.supp f w hf fw
  · rcases fw with ⟨h, _⟩ | h
    · exact hB.supp a w ha h
    · exact absurd h wx

theorem old_C2 (hB : Base B V) {a b x} (ha : B a) (hb : B b) :
    ∀ f w, C2 B a b x f → f w → w ≠ x → V w := by
  intro f w hf fw wx
  rcases hf with ⟨hf, _⟩ | ⟨z, _, _, rfl | rfl⟩
  · exact hB.supp f w hf fw
  · rcases fw with ⟨h, _⟩ | h
    · exact hB.supp a w ha h
    · exact absurd h wx
  · rcases fw with ⟨h, _⟩ | h
    · exact hB.supp b w hb h
    · exact absurd h wx

/- ---------------- explicit facets ---------------- -/
def T (x d p q r : Nat) : Cx := three (q4 x d p q) (q4 x d q r) (q4 x d p r)

macro "vs" : tactic =>
  `(tactic| (apply vs_ext; intro w; simp only [swap, q4]; omega))

theorem cone_eq {p q r d x} (h : D4 p q r d) (f : VS) :
    cone (q4 p q r d) x f ↔ T x d p q r f ∨ f = q4 p q r x := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
  have e1 : swap (q4 p q r d) p x = q4 x d q r := by vs
  have e2 : swap (q4 p q r d) q x = q4 x d p r := by vs
  have e3 : swap (q4 p q r d) r x = q4 x d p q := by vs
  have e4 : swap (q4 p q r d) d x = q4 p q r x := by vs
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases hz with rfl|rfl|rfl|rfl
    · rw [e1]; exact Or.inl (Or.inr (Or.inl rfl))
    · rw [e2]; exact Or.inl (Or.inr (Or.inr rfl))
    · rw [e3]; exact Or.inl (Or.inl rfl)
    · exact Or.inr e4
  · rintro ((rfl|rfl|rfl)|rfl)
    · exact ⟨r, by simp [q4], e3.symm⟩
    · exact ⟨p, by simp [q4], e1.symm⟩
    · exact ⟨q, by simp [q4], e2.symm⟩
    · exact ⟨d, by simp [q4], e4.symm⟩

theorem cone2_eq {p q r d e x} (h : D5 p q r d e) (f : VS) :
    cone2 (q4 p q r d) (q4 p q r e) x f ↔ T x d p q r f ∨ T x e p q r f := by
  obtain ⟨⟨h1,h2,h3,h4,h5,h6⟩,h7,h8,h9,h10⟩ := h
  have a1 : swap (q4 p q r d) p x = q4 x d q r := by vs
  have a2 : swap (q4 p q r d) q x = q4 x d p r := by vs
  have a3 : swap (q4 p q r d) r x = q4 x d p q := by vs
  have b1 : swap (q4 p q r e) p x = q4 x e q r := by vs
  have b2 : swap (q4 p q r e) q x = q4 x e p r := by vs
  have b3 : swap (q4 p q r e) r x = q4 x e p q := by vs
  constructor
  · rintro ⟨z, za, zb, hf⟩
    have hz : z = p ∨ z = q ∨ z = r := by
      simp only [q4] at za zb; omega
    rcases hz with rfl|rfl|rfl <;> rcases hf with rfl|rfl
    · exact Or.inl (Or.inr (Or.inl a1))
    · exact Or.inr (Or.inr (Or.inl b1))
    · exact Or.inl (Or.inr (Or.inr a2))
    · exact Or.inr (Or.inr (Or.inr b2))
    · exact Or.inl (Or.inl a3)
    · exact Or.inr (Or.inl b3)
  · rintro ((rfl|rfl|rfl)|(rfl|rfl|rfl))
    · exact ⟨r, by simp [q4], by simp [q4], Or.inl a3.symm⟩
    · exact ⟨p, by simp [q4], by simp [q4], Or.inl a1.symm⟩
    · exact ⟨q, by simp [q4], by simp [q4], Or.inl a2.symm⟩
    · exact ⟨r, by simp [q4], by simp [q4], Or.inr b3.symm⟩
    · exact ⟨p, by simp [q4], by simp [q4], Or.inr b1.symm⟩
    · exact ⟨q, by simp [q4], by simp [q4], Or.inr b2.symm⟩

theorem T_has {x d p q r f} (h : T x d p q r f) : f x ∧ f d := by
  rcases h with rfl|rfl|rfl <;> simp [q4]

theorem T_not {x d e p q r f} (h : T x d p q r f) (hex : e ≠ x) (hed : e ≠ d)
    (hp : e ≠ p) (hq : e ≠ q) (hr : e ≠ r) : ¬ f e := by
  rcases h with rfl|rfl|rfl <;> simp [q4, *]

theorem T_iff {x d p q r : Nat} (h1 : p≠q) (h2 : p≠r) (h3 : q≠r) (f : VS) :
    T x d p q r f ↔ ∃ u, (u = p ∨ u = q ∨ u = r) ∧
      f = fun w => w = x ∨ w = d ∨ ((w = p ∨ w = q ∨ w = r) ∧ w ≠ u) := by
  have e : ∀ u a b : Nat, (∀ w, (w = a ∨ w = b) ↔ ((w = p ∨ w = q ∨ w = r) ∧ w ≠ u)) →
      q4 x d a b = fun w => w = x ∨ w = d ∨ ((w = p ∨ w = q ∨ w = r) ∧ w ≠ u) := by
    intro u a b h; apply vs_ext; intro w
    exact or_congr Iff.rfl (or_congr Iff.rfl (h w))
  have er := e r p q (fun w => by omega)
  have ep := e p q r (fun w => by omega)
  have eq := e q p r (fun w => by omega)
  constructor
  · rintro (rfl|rfl|rfl)
    · exact ⟨r, Or.inr (Or.inr rfl), er⟩
    · exact ⟨p, Or.inl rfl, ep⟩
    · exact ⟨q, Or.inr (Or.inl rfl), eq⟩
  · rintro ⟨u, rfl|rfl|rfl, rfl⟩
    · exact Or.inr (Or.inl ep.symm)
    · exact Or.inr (Or.inr eq.symm)
    · exact Or.inl er.symm

theorem perm3 {p q r p' q' r' : Nat} (h1 : p≠q) (h2 : p≠r) (h3 : q≠r)
    (k1 : p'≠q') (k2 : p'≠r') (k3 : q'≠r')
    (hp : p = p' ∨ p = q' ∨ p = r') (hq : q = p' ∨ q = q' ∨ q = r')
    (hr : r = p' ∨ r = q' ∨ r = r') :
    (∀ y, q4 p q r y = q4 p' q' r' y) ∧ (∀ x d, T x d p q r = T x d p' q' r') := by
  have main : ∀ w, (w = p ∨ w = q ∨ w = r) ↔ (w = p' ∨ w = q' ∨ w = r') := by
    intro w; omega
  refine ⟨fun y => ?_, fun x d => ?_⟩
  · apply vs_ext; intro w; have := main w; simp only [q4]; omega
  · apply cx_ext; intro f
    rw [T_iff h1 h2 h3, T_iff k1 k2 k3]
    simp only [main]

/- ---------------- symmetries of the move predicates ---------------- -/
theorem q4_st (s t p q : Nat) : q4 s t p q = q4 t s p q := by vs
theorem C2_comm (B : Cx) (a b : VS) (x : Nat) : C2 B a b x = C2 B b a x := by
  have h1 : two a b = two b a := cx_ext fun f => by simp only [two]; exact or_comm
  have h2 : cone2 a b x = cone2 b a x := by
    apply cx_ext; intro f
    constructor <;> rintro ⟨z, u, v, h⟩ <;> exact ⟨z, v, u, h.symm⟩
  simp only [C2, h1, h2]

theorem tet_sub {σ a : VS} (hs : IsTet σ) (ha : IsTet a) (h : ∀ w, σ w → a w) : σ = a := by
  obtain ⟨p,q,r,s,⟨h1,h2,h3,h4,h5,h6⟩,rfl⟩ := hs
  obtain ⟨a1,a2,a3,a4,_,rfl⟩ := ha
  have hp : q4 a1 a2 a3 a4 p := h p (Or.inl rfl)
  have hq : q4 a1 a2 a3 a4 q := h q (Or.inr (Or.inl rfl))
  have hr : q4 a1 a2 a3 a4 r := h r (Or.inr (Or.inr (Or.inl rfl)))
  have hs' : q4 a1 a2 a3 a4 s := h s (Or.inr (Or.inr (Or.inr rfl)))
  unfold q4 at hp hq hr hs'
  rcases hp with rfl|rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl|rfl <;> (try contradiction) <;>
    rcases hr with rfl|rfl|rfl|rfl <;> (try contradiction) <;>
    rcases hs' with rfl|rfl|rfl|rfl <;> (try contradiction) <;>
    (apply vs_ext; intro w; simp only [q4, or_comm, or_left_comm])

/- ---------------- the two nontrivial set identities ---------------- -/
section
variable {B : Cx} {V : VS}

theorem id23 (hB : Base B V) {p q r d e x} (h : D5 p q r d e) (hx : ¬ V x)
    (ha : B (q4 p q r d)) (hb : B (q4 p q r e)) :
    repl (C1 B (q4 p q r d) x) (two (q4 p q r x) (q4 p q r e)) (T x e p q r)
      = C2 B (q4 p q r d) (q4 p q r e) x := by
  apply cx_ext; intro f
  have D := h.1
  have n1 : B f → f ≠ q4 p q r x := fun hf =>
    (vs_ne x (by simp [q4]) (nx hB hx hf)).symm
  have n2 : B f → ¬ T x d p q r f := fun hf k => nx hB hx hf (T_has k).1
  have n3 : T x d p q r f → f ≠ q4 p q r x ∧ f ≠ q4 p q r e := by
    intro k
    refine ⟨?_, ?_⟩
    · have hd : ¬ q4 p q r x d := by
        obtain ⟨⟨_,_,h3,_,h5,h6⟩,_⟩ := h
        have : d ≠ x := fun k => hx (k ▸ hB.supp _ d ha (by simp [q4]))
        simp only [q4]; omega
      exact vs_ne d (T_has k).2 hd
    · exact vs_ne x (T_has k).1 (nx hB hx hb)
  simp only [C1, C2, repl, one, two, cone_eq D, cone2_eq h]
  constructor
  · rintro (⟨(⟨hf, na⟩ | (k | k)), n⟩ | k)
    · exact Or.inl ⟨hf, fun c => c.elim na (fun c => n (Or.inr c))⟩
    · exact Or.inr (Or.inl k)
    · exact absurd (Or.inl k) n
    · exact Or.inr (Or.inr k)
  · rintro (⟨hf, n⟩ | (k | k))
    · exact Or.inl ⟨Or.inl ⟨hf, fun c => n (Or.inl c)⟩,
        fun c => c.elim (n1 hf) (fun c => n (Or.inr c))⟩
    · exact Or.inl ⟨Or.inr (Or.inl k), fun c => c.elim (n3 k).1 (n3 k).2⟩
    · exact Or.inr k

theorem id32 (hB : Base B V) {p q r d e x} (h : D5 p q r d e) (hx : ¬ V x)
    (ha : B (q4 p q r d)) (hb : B (q4 p q r e)) :
    repl (C2 B (q4 p q r d) (q4 p q r e) x) (T x d p q r)
        (two (q4 p q r x) (q4 p q r d))
      = C1 B (q4 p q r e) x := by
  apply cx_ext; intro f
  obtain ⟨⟨h1,h2,h3,h4,h5,h6⟩,h7,h8,h9,h10⟩ := h
  have h' : D5 p q r d e := ⟨⟨h1,h2,h3,h4,h5,h6⟩,h7,h8,h9,h10⟩
  have De : D4 p q r e := ⟨h1,h2,h7,h4,h8,h9⟩
  have dx : d ≠ x := fun k => hx (k ▸ hB.supp _ d ha (by simp [q4]))
  have n2 : B f → ¬ T x d p q r f := fun hf k => nx hB hx hf (T_has k).1
  have n3 : T x e p q r f → ¬ T x d p q r f := fun k k' =>
    T_not k dx h10 h3.symm h5.symm h6.symm (T_has k').2
  have n4 : f = q4 p q r x → ¬ T x d p q r f := by
    rintro rfl k
    have := (T_has k).2
    simp only [q4] at this; omega
  have n5 : f = q4 p q r d → f ≠ q4 p q r e := by
    rintro rfl
    exact vs_ne d (by simp [q4]) (by simp only [q4]; omega)
  simp only [C1, C2, repl, one, two, cone_eq De, cone2_eq h']
  constructor
  · rintro (⟨(⟨hf, n⟩ | (k | k)), m⟩ | (k | k))
    · exact Or.inl ⟨hf, fun c => n (Or.inr c)⟩
    · exact absurd k m
    · exact Or.inr (Or.inl k)
    · exact Or.inr (Or.inr k)
    · exact Or.inl ⟨k ▸ ha, n5 k⟩
  · rintro (⟨hf, n⟩ | (k | k))
    · by_cases c : f = q4 p q r d
      · exact Or.inr (Or.inr c)
      · exact Or.inl ⟨Or.inl ⟨hf, fun z => z.elim c n⟩, n2 hf⟩
    · exact Or.inl ⟨Or.inr (Or.inr k), n3 k⟩
    · exact Or.inr (Or.inl k)

/- ---------------- moves out of each class ---------------- -/
theorem c0_no23 (hB : Base B V) {K'} : ¬ M23 B K' := by
  rintro ⟨p,q,r,s,t,h,ha,hb,hno,_⟩
  obtain ⟨_,_,_,_,hst⟩ := h
  have vs : V s := hB.supp _ s ha (by simp [q4])
  have vt : V t := hB.supp _ t hb (by simp [q4])
  obtain ⟨f,_,_,_,_,⟨hf,fs,ft⟩,_⟩ := hB.four s t vs vt hst
  exact hno f hf fs ft

theorem c0_no32 (hB : Base B V) {K'} : ¬ M32 B K' := by
  rintro ⟨p,q,r,s,t,h,hc,hex,_,_⟩
  obtain ⟨_,_,_,_,hst⟩ := h
  have m := hc (q4 s t p q) (Or.inl rfl)
  have vs : V s := hB.supp _ s m (by simp [q4])
  have vt : V t := hB.supp _ t m (by simp [q4])
  exact not_four _ _ _ hex (hB.four s t vs vt hst)

theorem c0_no41 (hB : Base B V) {K'} : ¬ M41 B K' := by
  rintro ⟨σ,v,ht,hv,hc,hstar,_,_⟩
  exact no41_old hB (x := v+1) (fun f w hf fw _ => hB.supp f w hf fw) hB.four
    ht hv hc hstar (by omega)

theorem c1_23 (hB : Base B V) {a x K'} (ha : B a) (hx : ¬ V x)
    (m : M23 (C1 B a x) K') :
    ∃ b, B b ∧ Adj a b ∧ K' = C2 B a b x := by
  obtain ⟨p,q,r,s,t,h,h1,h2,hno,rfl⟩ := m
  have main : ∀ s t, D5 p q r s t → C1 B a x (q4 p q r s) → C1 B a x (q4 p q r t) →
      s = x → ∃ b, B b ∧ Adj a b ∧
        repl (C1 B a x) (two (q4 p q r s) (q4 p q r t)) (T s t p q r) = C2 B a b x := by
    intro s t h h1 h2 sx
    subst sx
    obtain ⟨⟨d1,d2,d3,d4,d5,d6⟩,d7,d8,d9,d10⟩ := h
    have c1 : cone a s (q4 p q r s) := by
      rcases h1 with ⟨k,_⟩ | k
      · exact absurd (by simp [q4]) (nx hB hx k)
      · exact k
    obtain ⟨z, az, e⟩ := c1
    have hpz : p ≠ z ∧ q ≠ z ∧ r ≠ z := by
      have key : ∀ w, q4 p q r s w → w ≠ s → w ≠ z := by
        intro w hw ws
        rw [e] at hw
        rcases hw with ⟨_, n⟩ | k
        · exact n
        · exact absurd k ws
      exact ⟨key p (by simp [q4]) d3, key q (by simp [q4]) d5, key r (by simp [q4]) d6⟩
    have ea : a = q4 p q r z := by
      apply vs_ext; intro w
      by_cases wz : w = z
      · subst wz; exact iff_of_true az (by simp [q4])
      by_cases ws : w = s
      · subst ws
        refine iff_of_false (nx hB hx ha) ?_
        have : w ≠ z := wz
        simp only [q4]; omega
      have := congrFun e w
      simp only [swap, q4, eq_iff_iff] at this ⊢
      simp [wz, ws] at this ⊢
      exact this.symm
    have b2 : B (q4 p q r t) ∧ q4 p q r t ≠ a := by
      rcases h2 with k | k
      · exact k
      · obtain ⟨y, _, e'⟩ := k
        have : q4 p q r t s := by rw [e']; exact Or.inr rfl
        simp only [q4] at this; omega
    have tz : t ≠ z := fun k => b2.2 (by rw [ea, k])
    have D : D5 p q r z t :=
      ⟨⟨d1,d2,hpz.1,d4,hpz.2.1,hpz.2.2⟩, d7, d8, d9, tz.symm⟩
    refine ⟨_, b2.1, ⟨p,q,r,z,t,D,ea,rfl⟩, ?_⟩
    rw [ea]
    exact id23 hB D hx (ea ▸ ha) b2.1
  obtain ⟨⟨d1,d2,d3,d4,d5,d6⟩,d7,d8,d9,d10⟩ := h
  by_cases sx : s = x
  · exact main s t ⟨⟨d1,d2,d3,d4,d5,d6⟩,d7,d8,d9,d10⟩ h1 h2 sx
  by_cases tx : t = x
  · obtain ⟨b,hb,adj,eq⟩ := main t s ⟨⟨d1,d2,d7,d4,d8,d9⟩,d3,d5,d6,d10.symm⟩ h2 h1 tx
    refine ⟨b,hb,adj, ?_⟩
    rw [← eq]
    have e2 : two (q4 p q r s) (q4 p q r t) = two (q4 p q r t) (q4 p q r s) :=
      cx_ext fun f => by simp only [two]; exact or_comm
    have e3 : three (q4 s t p q) (q4 s t q r) (q4 s t p r) = T t s p q r := by
      simp only [T, q4_st s t]
    rw [e2, e3]
  have vs : V s := by
    rcases h1 with ⟨k,_⟩ | k
    · exact hB.supp _ s k (by simp [q4])
    · obtain ⟨z,_,e⟩ := k
      exact old_C1 hB ha (x := x) _ s (Or.inr ⟨z, ‹_›, e⟩) (by simp [q4]) sx
  have vt : V t := old_C1 hB ha _ t h2 (by simp [q4]) tx
  obtain ⟨f,_,_,_,_,⟨hf,fs,ft⟩,_⟩ := four_C1 hB ha hx vs vt d10
  exact absurd ft (fun ft => hno f hf fs ft)

theorem c1_no32 (hB : Base B V) {a x K'} (ha : B a) (hx : ¬ V x) :
    ¬ M32 (C1 B a x) K' := by
  rintro ⟨p,q,r,s,t,h,hc,hex,htri,_⟩
  obtain ⟨⟨d1,d2,d3,d4,d5,d6⟩,d7,d8,d9,d10⟩ := h
  have main : ∀ s t, s ≠ t → p ≠ s → q ≠ s → r ≠ s → p ≠ t → q ≠ t → r ≠ t → s = x →
      C1 B a x (q4 s t p q) → C1 B a x (q4 s t q r) → False := by
    intro s t st ps qs rs pt qt rt sx m1 m2
    subst sx
    have get : ∀ f : VS, f s → C1 B a s f → ∀ w, f w → w ≠ s → a w := by
      intro f fs m w fw ws
      rcases m with ⟨k,_⟩ | ⟨z,_,rfl⟩
      · exact absurd fs (nx hB hx k)
      · rcases fw with ⟨k,_⟩ | k
        · exact k
        · exact absurd k ws
    have g1 := get _ (by simp [q4]) m1
    have g2 := get _ (by simp [q4]) m2
    have at_ : a t := g1 t (by simp [q4]) st.symm
    have ap : a p := g1 p (by simp [q4]) ps
    have aq : a q := g1 q (by simp [q4]) qs
    have ar : a r := g2 r (by simp [q4]) rs
    exact htri (swap a t s) (Or.inr ⟨t, at_, rfl⟩)
      (Or.inl ⟨ap, pt⟩) (Or.inl ⟨aq, qt⟩) (Or.inl ⟨ar, rt⟩)
  have m1 := hc (q4 s t p q) (Or.inl rfl)
  have m2 := hc (q4 s t q r) (Or.inr (Or.inl rfl))
  by_cases sx : s = x
  · exact main s t d10 d3 d5 d6 d7 d8 d9 sx m1 m2
  by_cases tx : t = x
  · exact main t s d10.symm d7 d8 d9 d3 d5 d6 tx (q4_st s t p q ▸ m1) (q4_st s t q r ▸ m2)
  have vs : V s := old_C1 hB ha _ s m1 (by simp [q4]) sx
  have vt : V t := old_C1 hB ha _ t m1 (by simp [q4]) tx
  exact not_four _ _ _ hex (four_C1 hB ha hx vs vt d10)

theorem c1_41 (hB : Base B V) {a x K'} (ha : B a) (hx : ¬ V x)
    (m : M41 (C1 B a x) K') : K' = B := by
  obtain ⟨σ,v,ht,hv,hc,hstar,_,rfl⟩ := m
  by_cases vx : v = x
  · subst vx
    have sub : ∀ w, σ w → a w := by
      intro w hw
      have ne := (sigma_vertex ht hv hc hw).2
      have : ∃ u, σ u ∧ u ≠ w := by
        obtain ⟨p,q,r,s,⟨h1,_⟩,e⟩ := ht
        by_cases h : p = w
        · exact ⟨q, by rw [e]; simp [q4], by omega⟩
        · exact ⟨p, by rw [e]; simp [q4], h⟩
      obtain ⟨u, hu, uw⟩ := this
      have m := hc (swap σ u v) ⟨u, hu, rfl⟩
      have fw : swap σ u v w := Or.inl ⟨hw, uw.symm⟩
      rcases m with ⟨k,_⟩ | ⟨z,_,e⟩
      · exact absurd (Or.inr rfl) (nx hB hx k)
      · rw [e] at fw
        rcases fw with ⟨k,_⟩ | k
        · exact k
        · exact absurd k.symm ne
    have e := tet_sub ht (hB.tet a ha) sub
    subst e
    exact repl_inverse (fun f h => by cases h; exact ha)
      (fun f h k => by obtain ⟨z,_,rfl⟩ := h; exact nx hB hx k (Or.inr rfl))
  · exact (no41_old hB (old_C1 hB ha) (fun u w => four_C1 hB ha hx) ht hv hc hstar vx).elim

/-- In C2 every face vertex has at least four facets with x. -/
theorem four_face {p q r d e x u} (h : D5 p q r d e) (hx : ¬ V x) (hB : Base B V)
    (ha : B (q4 p q r d)) (hb : B (q4 p q r e)) (hu : u = p ∨ u = q ∨ u = r) :
    Four (C2 B (q4 p q r d) (q4 p q r e) x) x u := by
  have h' := h
  obtain ⟨⟨h1,h2,h3,h4,h5,h6⟩,h7,h8,h9,h10⟩ := h
  have dx : d ≠ x := fun k => hx (k ▸ hB.supp _ d ha (by simp [q4]))
  have ex : e ≠ x := fun k => hx (k ▸ hB.supp _ e hb (by simp [q4]))
  have px : p ≠ x := fun k => hx (k ▸ hB.supp _ p ha (by simp [q4]))
  have qx : q ≠ x := fun k => hx (k ▸ hB.supp _ q ha (by simp [q4]))
  have rx : r ≠ x := fun k => hx (k ▸ hB.supp _ r ha (by simp [q4]))
  have mem : ∀ f, (T x d p q r f ∨ T x e p q r f) → f x → f u →
      C2 B (q4 p q r d) (q4 p q r e) x f ∧ f x ∧ f u :=
    fun f k fx fu => ⟨Or.inr ((cone2_eq h' f).2 k), fx, fu⟩
  have nq : ∀ a b c d w : Nat, w ≠ a → w ≠ b → w ≠ c → w ≠ d → ¬ q4 a b c d w := by
    intro a b c d w n1 n2 n3 n4 k
    rcases k with k|k|k|k
    · exact n1 k
    · exact n2 k
    · exact n3 k
    · exact n4 k
  have old : ∀ z, (z = p ∨ z = q ∨ z = r) → z ≠ x ∧ z ≠ d ∧ z ≠ e := by
    rintro z (rfl|rfl|rfl)
    · exact ⟨px, h3, h7⟩
    · exact ⟨qx, h5, h8⟩
    · exact ⟨rx, h6, h9⟩
  have pick : ∀ v w, v ≠ w → (v = p ∨ v = q ∨ v = r) → (w = p ∨ w = q ∨ w = r) → u ≠ v → u ≠ w →
      (∀ y, T x y p q r (q4 x y u v) ∧ T x y p q r (q4 x y u w)) →
      Four (C2 B (q4 p q r d) (q4 p q r e) x) x u := by
    intro v w vw hv hw uv uw t
    have ov := old v hv
    have ou := old u hu
    have ow := old w hw
    have nv : ∀ y, y ≠ v → ¬ q4 x y u w v := fun y yv =>
      nq _ _ _ _ _ ov.1 yv.symm uv.symm vw
    have nd : ∀ z, d ≠ u → d ≠ z → ¬ q4 x e u z d := fun z du dz => nq _ _ _ _ _ dx h10 du dz
    refine ⟨q4 x d u v, q4 x d u w, q4 x e u v, q4 x e u w, ⟨?_,?_,?_,?_,?_,?_⟩,
      mem _ (Or.inl (t d).1) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))),
      mem _ (Or.inl (t d).2) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))),
      mem _ (Or.inr (t e).1) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))),
      mem _ (Or.inr (t e).2) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl)))⟩
    · exact vs_ne v (Or.inr (Or.inr (Or.inr rfl))) (nv d ov.2.1.symm)
    · exact vs_ne d (Or.inr (Or.inl rfl)) (nd v ou.2.1.symm ov.2.1.symm)
    · exact vs_ne d (Or.inr (Or.inl rfl)) (nd w ou.2.1.symm ow.2.1.symm)
    · exact vs_ne d (Or.inr (Or.inl rfl)) (nd v ou.2.1.symm ov.2.1.symm)
    · exact vs_ne d (Or.inr (Or.inl rfl)) (nd w ou.2.1.symm ow.2.1.symm)
    · exact vs_ne v (Or.inr (Or.inr (Or.inr rfl)))
        (nq _ _ _ _ _ ov.1 ov.2.2 uv.symm vw)
  have c : ∀ y a b, q4 x y a b = q4 x y b a := fun y a b => by vs
  rcases hu with rfl|rfl|rfl
  · exact pick q r h4 (by simp) (by simp) h1 h2
      (fun y => ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩)
  · exact pick p r h2 (by simp) (by simp) h1.symm h4
      (fun y => ⟨Or.inl (c y _ _), Or.inr (Or.inl rfl)⟩)
  · exact pick p q h1 (by simp) (by simp) h2.symm h4.symm
      (fun y => ⟨Or.inr (Or.inr (c y _ _)), Or.inr (Or.inl (c y _ _))⟩)

theorem c2_32 (hB : Base B V) {a b x K'} (ha : B a) (hb : B b) (adj : Adj a b) (hx : ¬ V x)
    (m : M32 (C2 B a b x) K') :
    ∃ c, B c ∧ K' = C1 B c x := by
  obtain ⟨p,q,r,s,t,h,hc,hex,htri,rfl⟩ := m
  obtain ⟨⟨d1,d2,d3,d4,d5,d6⟩,d7,d8,d9,d10⟩ := h
  have main : ∀ s t, s ≠ t → p ≠ s → q ≠ s → r ≠ s → p ≠ t → q ≠ t → r ≠ t → s = x →
      (∀ f, T s t p q r f → C2 B a b x f) →
      (∀ f, C2 B a b x f → f s → f t → T s t p q r f) →
      ∃ c, B c ∧ repl (C2 B a b x) (T s t p q r) (two (q4 p q r s) (q4 p q r t)) = C1 B c x := by
    intro s t st ps qs rs pt qt rt sx hc hex
    subst sx
    obtain ⟨p',q',r',d,e,D,ea,eb⟩ := adj
    subst ea eb
    have m1 := hc (q4 s t p q) (Or.inl rfl)
    have m2 := hc (q4 s t q r) (Or.inr (Or.inl rfl))
    have inC : ∀ f : VS, f s → C2 B (q4 p' q' r' d) (q4 p' q' r' e) s f →
        T s d p' q' r' f ∨ T s e p' q' r' f := by
      intro f fs m
      rcases m with ⟨k,_⟩ | k
      · exact absurd fs (nx hB hx k)
      · exact (cone2_eq D f).1 k
    have i1 := inC _ (by simp [q4]) m1
    have i2 := inC _ (by simp [q4]) m2
    have tF : ¬ (t = p' ∨ t = q' ∨ t = r') := fun k =>
      not_four _ _ _ hex (four_face D hx hB ha hb k)
    have tde : t = d ∨ t = e := by
      have ft : q4 s t p q t := by simp [q4]
      rcases i1 with k|k <;> rcases k with k|k|k <;> rw [k] at ft <;> simp only [q4] at ft <;>
        omega
    have fin : ∀ d e, D5 p' q' r' d e → B (q4 p' q' r' d) → B (q4 p' q' r' e) → t = d →
        (T s d p' q' r' (q4 s t p q) ∨ T s e p' q' r' (q4 s t p q)) →
        (T s d p' q' r' (q4 s t q r) ∨ T s e p' q' r' (q4 s t q r)) →
        ∃ c, B c ∧ repl (C2 B (q4 p' q' r' d) (q4 p' q' r' e) s) (T s t p q r)
          (two (q4 p q r s) (q4 p q r t)) = C1 B c s := by
      intro d e D ha hb td i1 i2
      subst td
      have D' := D
      obtain ⟨⟨e1,e2,e3,e4,e5,e6⟩,e7,e8,e9,e10⟩ := D'
      have face : ∀ f : VS, f t → (T s t p' q' r' f ∨ T s e p' q' r' f) →
          ∀ w, f w → w ≠ s → w ≠ t → (w = p' ∨ w = q' ∨ w = r') := by
        intro f ft k w fw ws wt
        rcases k with k|k
        · rcases k with rfl|rfl|rfl <;> simp only [q4] at fw <;> omega
        · exact absurd ft (T_not k st.symm e10 e3.symm e5.symm e6.symm)
      have hp := face _ (by simp [q4]) i1 p (by simp [q4]) ps pt
      have hq := face _ (by simp [q4]) i1 q (by simp [q4]) qs qt
      have hr := face _ (by simp [q4]) i2 r (by simp [q4]) rs rt
      obtain ⟨eq1, eq2⟩ := perm3 d1 d2 d4 e1 e2 e4 hp hq hr
      refine ⟨_, hb, ?_⟩
      rw [eq1 s, eq1 t, eq2 s t]
      exact id32 hB D hx ha hb
    rcases tde with td | te
    · exact fin d e D ha hb td i1 i2
    · obtain ⟨⟨e1,e2,e3,e4,e5,e6⟩,e7,e8,e9,e10⟩ := D
      have D' : D5 p' q' r' e d :=
        ⟨⟨e1,e2,e7,e4,e8,e9⟩, e3, e5, e6, e10.symm⟩
      rw [C2_comm]
      exact fin e d D' hb ha te i1.symm i2.symm
  have e3 : three (q4 s t p q) (q4 s t q r) (q4 s t p r) = T s t p q r := rfl
  have e4 : T s t p q r = T t s p q r := by simp only [T, q4_st s t]
  have m1 := hc (q4 s t p q) (Or.inl rfl)
  rw [e3]
  by_cases sx : s = x
  · exact main s t d10 d3 d5 d6 d7 d8 d9 sx hc hex
  by_cases tx : t = x
  · obtain ⟨c, hcB, eq⟩ := main t s d10.symm d7 d8 d9 d3 d5 d6 tx
      (fun f k => hc f (by rw [← e4] at k; exact k))
      (fun f k ft fs => by rw [← e4]; exact hex f k fs ft)
    refine ⟨c, hcB, ?_⟩
    rw [← eq, e4]
    have e2 : two (q4 p q r s) (q4 p q r t) = two (q4 p q r t) (q4 p q r s) :=
      cx_ext fun f => by simp only [two]; exact or_comm
    rw [e2]
  have vs : V s := old_C2 hB ha hb _ s m1 (by simp [q4]) sx
  have vt : V t := old_C2 hB ha hb _ t m1 (by simp [q4]) tx
  exact (not_four _ _ _ hex (four_C2 hB ha hb adj hx vs vt d10)).elim

theorem c2_no41 (hB : Base B V) {a b x K'} (ha : B a) (hb : B b) (adj : Adj a b) (hx : ¬ V x) :
    ¬ M41 (C2 B a b x) K' := by
  rintro ⟨σ,v,ht,hv,hc,hstar,_,_⟩
  by_cases vx : v = x
  · subst vx
    have adj' := adj
    obtain ⟨p,q,r,d,e,D,ea,eb⟩ := adj'
    subst ea eb
    have verts : ∀ w, σ w → (w = p ∨ w = q ∨ w = r) ∨ w = d ∨ w = e := by
      intro w hw
      obtain ⟨⟨f, hf, fw, fv⟩, ne⟩ := sigma_vertex ht hv hc hw
      rcases hf with ⟨k,_⟩ | k
      · exact absurd fv (nx hB hx k)
      · rcases (cone2_eq D f).1 k with k|k <;> rcases k with rfl|rfl|rfl <;>
          simp only [q4] at fw <;> omega
    have : ∃ w, σ w ∧ (w = p ∨ w = q ∨ w = r) := by
      obtain ⟨a1,a2,a3,a4,⟨h1,h2,_,h4,_⟩,es⟩ := ht
      have v1 := verts a1 (by rw [es]; simp [q4])
      have v2 := verts a2 (by rw [es]; simp [q4])
      have v3 := verts a3 (by rw [es]; simp [q4])
      rcases v1 with k|k
      · exact ⟨a1, by rw [es]; simp [q4], k⟩
      rcases v2 with l|l
      · exact ⟨a2, by rw [es]; simp [q4], l⟩
      rcases v3 with m|m
      · exact ⟨a3, by rw [es]; simp [q4], m⟩
      omega
    obtain ⟨w, hw, wF⟩ := this
    exact cone_not_four ht hv hstar hw (four_face D hx hB ha hb wF)
  · exact no41_old hB (old_C2 hB ha hb) (fun u w => four_C2 hB ha hb adj hx) ht hv hc hstar vx

/- ---------------- main theorem ---------------- -/
theorem closure (hB : Base B V) {K K' : Cx} {d : Int} {k : Kind}
    (inv : Inv B V K d) (m : Move k K K') (cap : d + delta k ≤ 364) :
    Inv B V K' (d + delta k) := by
  rcases inv with ⟨rfl, rfl⟩ | ⟨a, x, ha, hx, rfl, rfl⟩ | ⟨a, b, x, ha, hb, adj, hx, rfl, rfl⟩
  · cases k
    · obtain ⟨σ, x, _, hσ, hfree, rfl⟩ := move14_forward m
      refine Or.inr (Or.inl ⟨σ, x, hσ, ?_, rfl, rfl⟩)
      intro hv
      obtain ⟨f, hf, fx⟩ := hB.cover x hv
      exact hfree f hf fx
    · exact (c0_no23 hB m).elim
    · exact (c0_no32 hB m).elim
    · exact (c0_no41 hB m).elim
  · cases k
    · simp [delta] at cap
    · obtain ⟨b, hb, adj, rfl⟩ := c1_23 hB ha hx m
      exact Or.inr (Or.inr ⟨a, b, x, ha, hb, adj, hx, rfl, rfl⟩)
    · exact (c1_no32 hB ha hx m).elim
    · exact Or.inl ⟨c1_41 hB ha hx m, rfl⟩
  · cases k
    · simp [delta] at cap
    · simp [delta] at cap
    · obtain ⟨c, hc, rfl⟩ := c2_32 hB ha hb adj hx m
      exact Or.inr (Or.inl ⟨c, x, hc, hx, rfl, rfl⟩)
    · exact (c2_no41 hB ha hb adj hx m).elim
end

/- ---------------- adapter to any concrete relation ---------------- -/
inductive Bounded {S} (Step : S → S → Prop) (defect : S → Int) (s0 : S) : S → Prop
  | refl : Bounded Step defect s0 s0
  | step {s s'} : Bounded Step defect s0 s → Step s s' → defect s' ≤ 364 →
      Bounded Step defect s0 s'

theorem no_descent {S} {B : Cx} {V : VS} (hB : Base B V)
    (Step : S → S → Prop) (Good : S → Prop) (facets : S → Cx) (defect : S → Int) (s0 : S)
    (h0 : Good s0 ∧ facets s0 = B ∧ defect s0 = 352)
    (sound : ∀ s s', Good s → Step s s' → Good s' ∧
      ∃ k, Move k (facets s) (facets s') ∧ defect s' = defect s + delta k) :
    ∀ s, Bounded Step defect s0 s → Inv B V (facets s) (defect s) ∧ 352 ≤ defect s := by
  intro s h
  have key : Good s ∧ Inv B V (facets s) (defect s) := by
    induction h with
    | refl => exact ⟨h0.1, Or.inl ⟨h0.2.1, h0.2.2⟩⟩
    | step _ st cap ih =>
      obtain ⟨g, k, mv, e⟩ := sound _ _ ih.1 st
      refine ⟨g, ?_⟩
      rw [e] at cap ⊢
      exact closure hB ih.2 mv cap
  refine ⟨key.2, ?_⟩
  rcases key.2 with ⟨_, e⟩ | ⟨_,_,_,_,_,e⟩ | ⟨_,_,_,_,_,_,_,_,e⟩ <;> omega

#print axioms closure
#print axioms no_descent
end U16