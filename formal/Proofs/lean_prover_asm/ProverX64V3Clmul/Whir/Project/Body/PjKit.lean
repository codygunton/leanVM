module

public import ProverX64V3Clmul.Whir.Project.Body.Stage
public import ProverX64V3Clmul.Whir.Project.Num

/-!
# The closure of `Terms::project`: writes to the projection's blocks, and the facts of a cut

- `Pj.same`, `Pj.setDot`, `Pj.setQ`: the projection in the blocks after a step that writes nothing of them, one pending dot, one dot of a block.
- `nbP`, `condT`, `condF`: a leaf's condition as a proposition about numbers. `num_at`: the numbers in a hypothesis.
- `HAt.set`: a cut's ghost that the cut does not mention may have any value. `Tk.good`: what `Good` asks of a cut of the closure.
-/

namespace ProverX64V3Clmul.Whir.Project.Walk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

@[expose] public section

/-- **A condition as a proposition about numbers.** -/
def nbP [Kraken.Labels] (E : Env) : SBool → Prop
  | .not b => ¬ nbP E b
  | .and a b => nbP E a ∧ nbP E b
  | .or a b => nbP E a ∨ nbP E b
  | .cmp .ult .W64 a b => nv E a < nv E b
  | .cmp .eq .W64 a b => nv E a = nv E b
  | .cmp .eq .W8 a b => nv E a = nv E b
  | b => nb E b = true

end

/-- The numbers in a hypothesis. -/
macro "num_at" h:ident : tactic => `(tactic| simp only [nbP, nv, nb, ok, okB, env_vars, Nat.reduceLeDiff, Nat.reduceSub, Nat.reducePow, ite_true, ite_false, Nat.reduceLT, true_and, and_true,
  false_implies, true_implies, implies_true, forall_const, Nat.not_lt_zero, Nat.and_self, decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true', Bool.not_eq_false', Nat.le_refl,
  Bool.or_eq_true, Bool.or_eq_false_iff, Bool.and_eq_true, Bool.and_eq_false_iff] at $h:ident)

public section

theorem nbP_iff [Kraken.Labels] {E : Env} : ∀ b : SBool, nb E b = true ↔ nbP E b := fun b ↦ by
  fun_induction nbP E b with
  | case1 b ih => unfold nb; rw [← ih]; simp
  | case2 a b iha ihb => unfold nb; rw [← iha, ← ihb]; simp
  | case3 a b iha ihb => unfold nb; rw [← iha, ← ihb]; simp
  | case4 a b => unfold nb; simp
  | case5 a b => unfold nb; simp
  | case6 a b => unfold nb; simp
  | case7 b => exact Iff.rfl

theorem condT [Kraken.Labels] {E : Env} {b : SBool} (h : b.eval E = true) (hok : okB E b) : nbP E b := (nbP_iff b).1 ((nb_eval b hok).symm.trans h)
theorem condF [Kraken.Labels] {E : Env} {b : SBool} (h : b.eval E = false) (hok : okB E b) : ¬ nbP E b := fun h' ↦ by
  rw [nb_eval b hok, (nbP_iff b).2 h'] at h; cases h

/-- The end of a loop by a count that goes up by one. -/
theorem inc_eq [Kraken.Labels] {E : Env} {i j : Nat} {v : Bool} (h : (SBool.cmp .eq .W64 (.bin .add .W64 (.var i) (.lit 1)) (.var j)).eval E = v) (hi : (E.vars i).toNat + 1 < 2 ^ 64) :
    ((E.vars i).toNat + 1 = (E.vars j).toNat) = (v = true) := by
  rw [ChunkWalk.ev_eq] at h
  have e : (Sym.eval E (.bin .add .W64 (.var i) (.lit 1))).toNat = (E.vars i).toNat + 1 := by
    show (BinOp.apply .add .W64 (E.vars i) (BitVec.ofNat 64 1)).toNat = _
    rw [ChunkWalk.add64, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [← h, decide_eq_true_eq, ← e]
  exact propext ⟨fun h ↦ BitVec.eq_of_toNat_eq h, fun h ↦ congrArg BitVec.toNat h⟩

/-- **A ghost that the cut does not mention** may have any value. -/
theorem HAt.set [Host] {x : Fx} {k : Nat} {A : Cut2} {new : List (BitVec 64 × Nat)} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (h : HAt x k A new P g st) (j : Nat) (v : BitVec 64) (hj : 18 ≤ j) (hf : stFree (some j) A.S = true ∧ A.rs.all (fun p ↦ p.1 != j) = true) (hP : P' (setG g j v) st.data) :
    HAt x k A new P' (setG g j v) st := by
  obtain ⟨f, hrs⟩ := hf
  simp only [List.all_eq_true, bne_iff_ne] at hrs
  have eR : A.regions (setG g j v) = A.regions g := regions_setG hrs
  exact ⟨h.at2.update (P := fun _ _ ↦ True) hj hrs f (fun _ ↦ Iff.rfl) trivial, h.hp,
    { h.regs with
      bound := by rw [eR]; exact h.regs.bound
      get := by rw [eR]; exact h.regs.get
      sep := by rw [eR]; exact h.regs.sep }, hP⟩

/-- **A walk from a cut**, with any jump table: the table is a hint that the walk checks. -/
theorem HAt.walkJ [Host] {x : Fx} {k : Nat} {A : Cut2} {new : List (BitVec 64 × Nat)} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (h : HAt x k A new P g st) (hx : Ok x) {code : List Directive} (hp : Placed code k) {j : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hrun : run code j cuts A.i A.S = some lv)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Eventually (x.c.tr (new ++ x.old)) R st') lv) : Eventually (x.c.tr (new ++ x.old)) R st :=
  At2.walkR (fun _ _ h ↦ .inl (step1Acc_iff.mp h)) hp h.at2 (h.regs.within hx h.at2.fixed) hrun hret cont

/-- The writes of a leaf to one region. -/
theorem lim_one [Host] {A : Cut2} {k : Nat} {g : Nat → BitVec 64} {d : MachineData} {r lo hi : Nat} {p : Nat × Nat} (hr : A.rs[r]? = some p) {b : BitVec 64} (hb : g p.1 = b) (hw : NoWrap b hi) {q : BitVec 64}
    (hq : InLim (A.envAt k g d) [(r, lo, hi)] q) : InRange b hi q := by
  obtain ⟨t, ht, bb, sz, hh, e1, e2⟩ := hq
  obtain rfl := List.mem_singleton.mp ht
  have : (A.envAt k g d).regions[r]? = some (g p.1, p.2) := by show (A.regions g)[r]? = _; rw [Cut.regions_get, hr]; rfl
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (this.symm.trans hh))
  rw [hb] at e1 e2
  exact (inRange_iff hw).2 ⟨by omega, e2⟩

theorem lim_none [Host] {A : Cut2} {k : Nat} {g : Nat → BitVec 64} {d : MachineData} {q : BitVec 64} : ¬ InLim (A.envAt k g d) [] q := by
  rintro ⟨_, h, _⟩; cases h

/-- A region's place and size at a cut. -/
theorem env_reg [Host] {A : Cut2} {k : Nat} {g : Nat → BitVec 64} {d : MachineData} {r : Nat} {p : Nat × Nat} (hr : A.rs[r]? = some p) {b : BitVec 64} (hb : g p.1 = b) :
    (A.envAt k g d).regions[r]? = some (b, p.2) := by
  show (A.regions g)[r]? = _; rw [Cut.regions_get, hr, ← hb]; rfl

end

end ProverX64V3Clmul.Whir.Project.Walk

namespace ProverX64V3Clmul.Whir.Project.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Project.Walk
open ProverAsm.Model.Whir.StackOpen (Projection getD_setIfInBounds' getD_modify')

public section

section
variable {y : Project.Lay} {t : Nat} {b : Pt}

theorem mem_m : (b.m, 24) ∈ five y t b := by simp [five]
theorem mem_f : (b.f, 1544) ∈ five y t b := by simp [five]
theorem mem_d : (b.d, 32 * y.P) ∈ five y t b := by simp [five]
theorem mem_s : (b.s, 1536) ∈ five y t b := by simp [five]
theorem mem_q : (b.q, 24 * (y.P * Body.len y t)) ∈ five y t b := by simp [five]

variable [Host] {x : Fx} {d d' : MachineData} {P : Projection}

/-- **The blocks have no common byte.** -/
theorem five_sep (hp : Hp x (five y t b) d) : ((∀ q, InRange b.m 24 q → ¬ InRange b.f 1544 q) ∧ (∀ q, InRange b.m 24 q → ¬ InRange b.d (32 * y.P) q) ∧
    (∀ q, InRange b.m 24 q → ¬ InRange b.s 1536 q) ∧ ∀ q, InRange b.m 24 q → ¬ InRange b.q (24 * (y.P * Body.len y t)) q) ∧ ((∀ q, InRange b.f 1544 q → ¬ InRange b.d (32 * y.P) q) ∧
    (∀ q, InRange b.f 1544 q → ¬ InRange b.s 1536 q) ∧ ∀ q, InRange b.f 1544 q → ¬ InRange b.q (24 * (y.P * Body.len y t)) q) ∧ ((∀ q, InRange b.d (32 * y.P) q → ¬ InRange b.s 1536 q) ∧
    ∀ q, InRange b.d (32 * y.P) q → ¬ InRange b.q (24 * (y.P * Body.len y t)) q) ∧ ∀ q, InRange b.s 1536 q → ¬ InRange b.q (24 * (y.P * Body.len y t)) q := by
  have := hp.sep
  simpa only [five, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_implies, implies_true, List.Pairwise.nil, and_true] using this

/-- A byte of a block that a step leaves. -/
theorem keepB {new : List (BitVec 64 × Nat)} {W : BitVec 64 → Prop} (hs : Same x new d.dmem d'.dmem W) {c : BitVec 64 × Nat} (hc : c ∈ new) (hn : ∀ q, InRange c.1 c.2 q → ¬ W q) {i : Nat} (hi : i < c.2) :
    d'.dmem.get? (c.1 + BitVec.ofNat 64 i) = d.dmem.get? (c.1 + BitVec.ofNat 64 i) := hs _ (.inr (.inr ⟨c, hc, inRange_lt hi⟩)) (hn _ (inRange_lt hi))

theorem keepW {new : List (BitVec 64 × Nat)} {W : BitVec 64 → Prop} (hs : Same x new d.dmem d'.dmem W) {c : BitVec 64 × Nat} (hc : c ∈ new) {o : Nat} {v : BitVec 64}
    (h : W8 d.dmem (c.1 + BitVec.ofNat 64 o) v) (ho : o + 8 ≤ c.2) (hn : ∀ i < 8, ¬ W (c.1 + BitVec.ofNat 64 (o + i))) : W8 d'.dmem (c.1 + BitVec.ofNat 64 o) v :=
  h.same fun t ht ↦ by rw [shift_add]; exact hs _ (.inr (.inr ⟨c, hc, inRange_lt (by omega)⟩)) (hn t ht)

/-- **A step that writes no byte of the blocks.** -/
theorem Pj.same (h : Pj y t b P d.dmem) {W : BitVec 64 → Prop} (hs : Same x (five y t b) d.dmem d'.dmem W) (hW : ∀ q, W q → ¬ ∃ c ∈ five y t b, InRange c.1 c.2 q) : Pj y t b P d'.dmem := by
  have k : ∀ {c : BitVec 64 × Nat}, c ∈ five y t b → ∀ q, InRange c.1 c.2 q → ¬ W q := fun hc q hq hw ↦ hW q hw ⟨_, hc, hq⟩
  have k8 : ∀ {c : BitVec 64 × Nat} {o : Nat} {v : BitVec 64}, c ∈ five y t b → o + 8 ≤ c.2 → W8 d.dmem (c.1 + BitVec.ofNat 64 o) v → W8 d'.dmem (c.1 + BitVec.ofNat 64 o) v :=
    fun hc ho hw ↦ keepW hs hc hw ho fun i hi ↦ k hc _ (inRange_lt (by omega))
  exact { h with
    q := h.q.same fun i hi ↦ keepB hs mem_q (k mem_q) hi
    s := h.s.same fun i hi ↦ keepB hs mem_s (k mem_s) (by show i < 1536; omega)
    m := h.m.same fun i hi ↦ keepB hs mem_m (k mem_m) (by show i < 24; omega)
    dt := fun i hi ↦ k8 mem_d (by show _ ≤ 32 * y.P; omega) (h.dt i hi)
    dv := fun i hi e he ↦ (h.dv i hi e he).same fun j hj ↦ by
      rw [shift_add]; exact keepB hs mem_d (k mem_d) (by show _ < 32 * y.P; omega)
    ft := (k8 (o := 0) mem_f (by show 0 + 8 ≤ 1544; omega) (by rw [show (b.f, 1544).1 + BitVec.ofNat 64 0 = b.f from BitVec.add_zero _]; exact h.ft)).zero
    fv := fun a ha ↦ (h.fv a ha).same fun j hj ↦ by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, shift_add]; exact keepB hs mem_f (k mem_f) (by show _ < 1544; omega) }

/-- **A step that writes pending dot `i`.** -/
theorem Pj.setDot (h : Pj y t b P d.dmem) (hp : Hp x (five y t b) d) {W : BitVec 64 → Prop} (hs : Same x (five y t b) d.dmem d'.dmem W) {i : Nat} (hi : i < y.P) (v : Option E)
    (hW : ∀ q, W q → InRange (b.d + BitVec.ofNat 64 (32 * i)) 32 q) (ht : W8 d'.dmem (b.d + BitVec.ofNat 64 (32 * i)) (if v.isSome then 1#64 else 0#64))
    (hv : ∀ e, v = some e → Els d'.dmem (b.d + BitVec.ofNat 64 (32 * i + 8)) 1 fun _ ↦ e) : Pj y t b { P with dots := P.dots.set! i v } d'.dmem := by
  have nw : NoWrap b.d (32 * y.P) := hp.noWrap mem_d
  have ei : (b.d + BitVec.ofNat 64 (32 * i)).toNat = b.d.toNat + 32 * i := ChunkWalk.toNat_off nw (by omega)
  have hW' : ∀ q, W q → b.d.toNat + 32 * i ≤ q.toNat ∧ q.toNat < b.d.toNat + 32 * i + 32 := fun q hq ↦ by
    have := (inRange_iff (by unfold NoWrap at nw; omega)).1 (hW q hq); omega
  have hWd : ∀ q, W q → InRange b.d (32 * y.P) q := fun q hq ↦ (inRange_iff nw).2 (by have := hW' q hq; omega)
  obtain ⟨⟨-, a1, -, -⟩, ⟨a2, -, -⟩, ⟨a3, a4⟩, -⟩ := five_sep hp
  have kq : ∀ q, InRange b.q (24 * (y.P * Body.len y t)) q → ¬ W q := fun q h1 h2 ↦ a4 q (hWd q h2) h1
  have ks : ∀ q, InRange b.s 1536 q → ¬ W q := fun q h1 h2 ↦ a3 q (hWd q h2) h1
  have km : ∀ q, InRange b.m 24 q → ¬ W q := fun q h1 h2 ↦ a1 q h1 (hWd q h2)
  have kf : ∀ q, InRange b.f 1544 q → ¬ W q := fun q h1 h2 ↦ a2 q h1 (hWd q h2)
  have kd : ∀ i' < y.P, i' ≠ i → ∀ u < 32, d'.dmem.get? (b.d + BitVec.ofNat 64 (32 * i' + u)) = d.dmem.get? (b.d + BitVec.ofNat 64 (32 * i' + u)) := fun i' hi' hne u hu ↦
    hs _ (.inr (.inr ⟨_, mem_d, inRange_lt (by show _ < 32 * y.P; omega)⟩)) fun hw ↦ by
      have := hW' _ hw
      rw [ChunkWalk.toNat_off nw (by omega)] at this
      omega
  have gd : ∀ i', (P.dots.setIfInBounds i v).getD i' none = if i = i' then v else P.dots.getD i' none := fun i' ↦ by
    rw [getD_setIfInBounds', h.ds]; simp [hi]
  exact { h with
    ds := by simpa using h.ds
    q := h.q.same fun i hi ↦ keepB hs mem_q kq hi
    s := h.s.same fun i hi ↦ keepB hs mem_s ks (by show i < 1536; omega)
    m := h.m.same fun i hi ↦ keepB hs mem_m km (by show i < 24; omega)
    dt := fun i' hi' ↦ by
      show W8 _ _ (if ((P.dots.setIfInBounds i v).getD i' none).isSome then _ else _)
      rw [gd]
      by_cases e : i = i'
      · subst e; rw [ite_eq_left rfl]; exact ht
      · rw [ite_eq_right e]
        exact (h.dt i' hi').same fun u hu ↦ by rw [shift_add]; exact kd i' hi' (Ne.symm e) u (by omega)
    dv := fun i' hi' e' he ↦ by
      have he : (P.dots.setIfInBounds i v).getD i' none = some e' := he
      rw [gd] at he
      by_cases e : i = i'
      · subst e; rw [ite_eq_left rfl] at he; exact hv _ he
      · rw [ite_eq_right e] at he
        exact (h.dv i' hi' e' he).same fun u hu ↦ by rw [shift_add, Nat.add_assoc]; exact kd i' hi' (Ne.symm e) _ (by omega)
    ft := h.ft.same fun u hu ↦ keepB hs mem_f kf (by show u < 1544; omega)
    fv := fun a ha ↦ (h.fv a ha).same fun j hj ↦ by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, shift_add]; exact keepB hs mem_f kf (by show _ < 1544; omega) }

/-- **A step that writes dot `j`** of the range's blocks. -/
theorem Pj.setQ (h : Pj y t b P d.dmem) (hp : Hp x (five y t b) d) {W : BitVec 64 → Prop} (hs : Same x (five y t b) d.dmem d'.dmem W) {j : Nat} (hj : j < y.P * Body.len y t) (v : E)
    (hW : ∀ q, W q → InRange (b.q + BitVec.ofNat 64 (24 * j)) 24 q) (hv : Els d'.dmem (b.q + BitVec.ofNat 64 (24 * j)) 1 fun _ ↦ v) :
    Pj y t b { P with q := P.q.set! j v } d'.dmem := by
  have nw : NoWrap b.q (24 * (y.P * Body.len y t)) := hp.noWrap mem_q
  have ei : (b.q + BitVec.ofNat 64 (24 * j)).toNat = b.q.toNat + 24 * j := ChunkWalk.toNat_off nw (by omega)
  have hW' : ∀ q, W q → b.q.toNat + 24 * j ≤ q.toNat ∧ q.toNat < b.q.toNat + 24 * j + 24 := fun q hq ↦ by
    have := (inRange_iff (by unfold NoWrap at nw; omega)).1 (hW q hq); omega
  have hWd : ∀ q, W q → InRange b.q (24 * (y.P * Body.len y t)) q := fun q hq ↦ (inRange_iff nw).2 (by have := hW' q hq; omega)
  obtain ⟨⟨-, -, -, a1⟩, ⟨-, -, a2⟩, ⟨-, a3⟩, a4⟩ := five_sep hp
  have kd : ∀ q, InRange b.d (32 * y.P) q → ¬ W q := fun q h1 h2 ↦ a3 q h1 (hWd q h2)
  have ks : ∀ q, InRange b.s 1536 q → ¬ W q := fun q h1 h2 ↦ a4 q h1 (hWd q h2)
  have km : ∀ q, InRange b.m 24 q → ¬ W q := fun q h1 h2 ↦ a1 q h1 (hWd q h2)
  have kf : ∀ q, InRange b.f 1544 q → ¬ W q := fun q h1 h2 ↦ a2 q h1 (hWd q h2)
  exact { h with
    qs := by simpa using h.qs
    q := fun i hi l hl ↦ by
      show W8 _ _ (ChunkWalk.limb ((P.q.setIfInBounds j v).getD i 0) l)
      rw [getD_setIfInBounds', h.qs]
      by_cases e : j = i
      · subst e; rw [ite_eq_left ⟨rfl, hj⟩]
        have := hv 0 (by decide) l hl
        rwa [shift_add, Nat.mul_zero, Nat.zero_add] at this
      · rw [ite_eq_right fun h ↦ e h.1]
        refine (h.q i hi l hl).same fun u hu ↦ ?_
        rw [shift_add]
        refine hs _ (.inr (.inr ⟨_, mem_q, inRange_lt (by show _ < 24 * (y.P * Body.len y t); omega)⟩)) fun hw ↦ ?_
        have := hW' _ hw
        rw [ChunkWalk.toNat_off nw (by omega)] at this
        omega
    s := h.s.same fun i hi ↦ keepB hs mem_s ks (by show i < 1536; omega)
    m := h.m.same fun i hi ↦ keepB hs mem_m km (by show i < 24; omega)
    dt := fun i hi ↦ (h.dt i hi).same fun u hu ↦ by rw [shift_add]; exact keepB hs mem_d kd (by show _ < 32 * y.P; omega)
    dv := fun i hi e he ↦ (h.dv i hi e he).same fun u hu ↦ by rw [shift_add]; exact keepB hs mem_d kd (by show _ < 32 * y.P; omega)
    ft := h.ft.same fun u hu ↦ keepB hs mem_f kf (by show u < 1544; omega)
    fv := fun a ha ↦ (h.fv a ha).same fun j hj ↦ by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, shift_add]; exact keepB hs mem_f kf (by show _ < 1544; omega) }

end

/-! ## A cut's regions -/

section
variable [Host] {x : Fx} {k kf ka kd : Nat} {y : Project.Lay} {t : Nat} {o : BitVec 64} {b : Pt}

/-- **What a cut of the closure asks of its facts**: the ghosts' values, its regions, its aliases. -/
theorem Tk.good (T : Tk x k kf ka kd y t o) {new : List (BitVec 64 × Nat)} {B : Cut2} {W : List Write} {rd ow : List (Nat × Nat)} {al : List (Sym × Nat × Int)}
    (hs : Walk.Shape { L0 with words := W } rd [] ow B) (ha : B.aliases = al ++ jobA) {P : (Nat → BitVec 64) → MachineData → Prop}
    (h : ∀ g d, Hp x new d → P g d → Gh y t o b g ∧ (∀ p ∈ rd, In x.Rd (g p.1) p.2) ∧ (∀ p ∈ ow, Bl new (g p.1) p.2) ∧ (ow.Pairwise fun p p' ↦ Apart (g p.1) p.2 (g p'.1) p'.2) ∧
      ∀ q ∈ al, ∃ p, (rd ++ ow)[q.2.1 - 33]? = some p ∧ 33 ≤ q.2.1 ∧ q.1.eval (B.envAt k g d) = g p.1 + BitVec.ofInt 64 q.2.2) : Good x k B new P := fun g d hP hp ↦ by
  obtain ⟨hg, h1, h2, h3, h4⟩ := h g d hp hP
  have hrs : B.rs = (17, 11992) :: (roL ++ (rd ++ ow)) := by
    rw [hs.rs, List.append_nil, ← List.append_assoc]; rfl
  refine ⟨T.regs hg hs hp h1 h2 h3, ali_ok hg hrs ha fun q hq ↦ ?_⟩
  obtain ⟨p, hp', h33, he⟩ := h4 q hq
  obtain ⟨r, hr⟩ : ∃ r, q.2.1 = 33 + r := ⟨q.2.1 - 33, by omega⟩
  rw [he, hr, rs_base (p := p)]
  rw [hr, Nat.add_sub_cancel_left] at hp'
  rw [hrs, show 33 + r = roL.length + r + 1 by rw [roL_len]; omega, List.getElem?_cons_succ, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  exact hp'

end

end

end ProverX64V3Clmul.Whir.Project.Body
