module

public import ProverAsm.Witness.X64.FromCommitted.Head.Steps
public meta import ProverAsm.Witness.X64.FromCommitted.Head.Walks

/-!
# `from_committed` up to the tasks: the slots

The slots' loops: `vec_loop` writes the first `vecN w` slots, `16` an iteration, `scal_loop` the rest. `slots_write` is one
iteration's memory: a window of slots after those written (`Slots`).
-/

namespace ProverAsm.Witness.X64.FromCommitted.Head

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.WitnessFromCommitted
open ProverAsm.Witness.X64.FromCommitted.Tail (jt LF Clean RtNow ult_eval eq_eval)
open ProverAsm.Witness.X64.BlockLanes.Into (tls0 wordAt_of_write)
open ProverAsm.Witness.X64.Tramp (eq_add_of_inRange)
open ProverAsm.Witness.X64.Tramp.Run (inRange_add)

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {y : Ctx} {g : Nat → BitVec 64} {st : MachineState}

/-- What holds in the loops. -/
def PL (y : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PE y g d ∧ W2 y g ∧ 0 < y.w ∧ g 34 ≠ 0 ∧ g 39 = BitVec.ofNat 64 (12800 * y.w) ∧
    RtNow y.x (slotBs y (g 34) ++ extBs y (g 33)) d.dmem

/-- Before the vector loop. -/
def P98 (y : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PL y g d ∧ 16 < y.w ∧ g 58 = BitVec.ofNat 64 (y.w - 1)

/-- **At the vector loop's head**, `i` slots written. -/
def P121 (y : Ctx) (i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PL y g d ∧ 16 < y.w ∧ g 55 = BitVec.ofNat 64 (vecN y.w) ∧ (i % 16 = 0 ∧ i + 16 ≤ vecN y.w) ∧
    g 48 = g 34 + BitVec.ofNat 64 (16 * i) ∧ g 49 = g 48 + BitVec.ofNat 64 192 ∧
    (∀ l < 4, g (50 + l) = BitVec.ofNat 64 (i + l)) ∧ g 54 = BitVec.ofNat 64 (vecN y.w - i) ∧
    Slots d.dmem (g 34) (g 33) y.w i

/-- **At the scalar loop's head**, `i` slots written. -/
def P171 (y : Ctx) (i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PL y g d ∧ i < y.w ∧ g 48 = g 34 + BitVec.ofNat 64 (16 * i) ∧ g 49 = g 48 + BitVec.ofNat 64 8 ∧
    g 56 = g 33 + BitVec.ofNat 64 (102400 * i) ∧ g 57 = BitVec.ofNat 64 (y.w - i) ∧
    Slots d.dmem (g 34) (g 33) y.w i

omit [Host] in
theorem bump {x : BitVec 64} {a b c : Nat} (h : a + b = c) :
    BitVec.ofNat 64 a + (x + BitVec.ofNat 64 b) = x + BitVec.ofNat 64 c := by
  rw [← h, BitVec.ofNat_add, BitVec.add_comm, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 b)]

omit [Host] in
theorem add_add {x : BitVec 64} {a b : Nat} :
    x + BitVec.ofNat 64 a + BitVec.ofNat 64 b = x + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

omit [Host] in
theorem slot_mem (h : 0 < y.w) {b e : BitVec 64} : (b, 16 * y.w) ∈ slotBs y b ++ extBs y e := by
  unfold slotBs; rw [ite_eq_left h]; exact List.mem_cons_self

/-- **One iteration's writes**: the slots `i` to `i + n`, in the window at ghost `48`. -/
theorem Ok.slotsWrite (hy : Ok y) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {st1 : MachineState}
    {S : SState} (hA : At2 k y.x.m0 224 y.x.Out (Hx y) A P g st (rtRel y.x.own)) {n i : Nat}
    (hAr : A.rs = rs ++ [(48, 16 * n)]) (hB : BaseG y g) (hm : Match (A.envAt k g st.data) S st1.data)
    {lim : List (Nat × Nat × Nat)} (hl : lim.all (limOk [(48, 16 * n)]) = true) (hwr : writesWithin S lim = true)
    (h0 : 0 < y.w) (hin : i + n ≤ y.w) (h48 : g 48 = g 34 + BitVec.ofNat 64 (16 * i))
    (hrt : RtNow y.x (slotBs y (g 34) ++ extBs y (g 33)) st.data.dmem) (hs : Slots st.data.dmem (g 34) (g 33) y.w i)
    (hw : ∀ q < n, ∃ a b, (∀ j < 8, findWrite 11 (16 * q + j) S.mem = some (a, j)) ∧
      (∀ j < 8, findWrite 11 (16 * q + 8 + j) S.mem = some (b, j)) ∧
      a.eval (A.envAt k g st.data) = g 33 + BitVec.ofNat 64 (102400 * (i + q)) ∧
      b.eval (A.envAt k g st.data) = BitVec.ofNat 64 (12800 * y.w)) :
    RtNow y.x (slotBs y (g 34) ++ extBs y (g 33)) st1.data.dmem ∧ Slots st1.data.dmem (g 34) (g 33) y.w (i + n) := by
  have hsz := hy.w_lt
  have hlf := hy.leaf hA hAr hB hm hl hwr
  have hmem := slot_mem h0 (b := g 34) (e := g 33)
  have hnw := (hrt.blockAt hmem).2.1
  unfold NoWrap at hnw
  simp only at hnw
  have at' : ∀ o < 16 * y.w, (g 34 + BitVec.ofNat 64 o).toNat = (g 34).toNat + o := fun o ho ↦ by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨Tramp.RtNow.frameBs hrt (tls0 _ _) (hm.kept_ro hA.wf) hlf fun p h ↦ ?_, fun j hj ↦ ?_⟩
  · refine h.imp (fun h ↦ h.offRt) fun ⟨q, hq, h⟩ ↦ ⟨_, hmem, ?_⟩
    obtain rfl := List.singleton_inj.mp hq
    obtain ⟨o, ho, rfl⟩ := eq_add_of_inRange h
    rw [h48, add_add]
    exact Tramp.Run.inRange_add (by simp only at ho; omega)
  · by_cases hji : j < i
    · refine (hs.keep hlf fun o ho h ↦ ?_) j hji
      rcases h with h | ⟨q, hq, h⟩
      · exact h.notNew ((hrt.block hmem (Tramp.Run.inRange_add (a := g 34) (i := o) (by show o < 16 * y.w; omega))).imp_left .inl)
      · obtain rfl := List.singleton_inj.mp hq
        obtain ⟨o', ho', e⟩ := eq_add_of_inRange h
        simp only at ho' e
        rw [h48, add_add] at e
        have := congrArg BitVec.toNat e
        rw [at' _ (by omega), at' _ (by omega)] at this
        omega
    · obtain ⟨a, b, h1, h2, e1, e2⟩ := hw (j - i) (by omega)
      have hr : (A.envAt k g st.data).regions[11]? = some (g 48, 16 * n) := reg_win hAr
      have w1 := wordAt_of_write hm hr (by omega) h1
      have w2 := wordAt_of_write hm hr (by omega) h2
      rw [h48, add_add] at w1 w2
      rw [e1, show 16 * i + 16 * (j - i) = 16 * j by omega, show i + (j - i) = j by omega] at w1
      rw [e2, show 16 * i + (16 * (j - i) + 8) = 16 * j + 8 by omega, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)] at w2
      exact ⟨w1, w2⟩

/-- The window is in the slots' block. -/
theorem winOut {d : DataMem} {n i : Nat} (hrt : RtNow y.x (slotBs y (g 34) ++ extBs y (g 33)) d) (h0 : 0 < y.w)
    (hin : i + n ≤ y.w) (h48 : g 48 = g 34 + BitVec.ofNat 64 (16 * i)) (p : Nat × Nat) (a : BitVec 64)
    (hp : [(48, 16 * n)] = [p]) (h : InRange (g p.1) p.2 a) : y.x.Out a ∨ Unm y.x.m0 a := by
  obtain rfl := List.singleton_inj.mp hp
  obtain ⟨o, ho, rfl⟩ := eq_add_of_inRange h
  refine blockOut hrt (slot_mem h0) ?_
  rw [h48, add_add]
  exact Tramp.Run.inRange_add (by simp only at ho; omega)

/-- The window's base. -/
theorem win_base {c : Cut2} {j N : Nat} (hc : c.rs = rs ++ [(j, N)]) {g : Nat → BitVec 64} {d : MachineData} :
    (c.envAt k g d).base 11 = g j := Env.base_eq (env := c.envAt k g d) (reg_win hc)

theorem winAlias {c : Cut2} {N o : Nat} (hc : c.rs = rs ++ [(48, N)]) (ha : c.aliases = [(.var 49, 11, (o : Int))])
    {g : Nat → BitVec 64} {d : MachineData} (h : g 49 = g 48 + BitVec.ofNat 64 o) :
    ∀ q ∈ c.aliases, q.1.eval (c.envAt k g d) = (c.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  rw [ha, List.mem_singleton] at hq
  subst hq
  show g 49 = (c.envAt k g d).base 11 + BitVec.ofInt 64 (o : Int)
  rw [win_base hc, h, BitVec.ofInt_natCast]

/-- **The slots' buffer in place**: to the vector loop, or to the scalar one with `16` slots or fewer. -/
theorem h76_step (hp : Placed code k) (hy : Ok y)
    (hA : At2 k y.x.m0 224 y.x.Out (Hx y) h76 (P76 y) g st (rtRel y.x.own)) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      (∃ g', At2 k y.x.m0 224 y.x.Out (Hx y) h98 (P98 y) g' st' (rtRel y.x.own)) ∨
        ∃ g', At2 k y.x.m0 224 y.x.Out (Hx y) h171 (P171 y 0) g' st' (rtRel y.x.own)) st := by
  obtain ⟨⟨⟨hB, h36, h30, hdf⟩, h31, hext⟩, hw2, h0, h⟩ := hA.p
  have hw := hy.w_lt
  have hls := less_eval (env := h76.envAt k g st.data) hw2 h30 h0 (by omega)
  have hlen : lenS.eval (h76.envAt k g st.data) = BitVec.ofNat 64 (12800 * y.w) := by
    unfold lenS
    rw [mul_eval, lit_eval, show (Sym.var 30).eval (h76.envAt k g st.data) = _ from h30, ← BitVec.ofNat_mul,
      Nat.mul_comm]
  have hc16 := ult_eval (env := h76.envAt k g st.data) (b := .lit 16) hls rfl (by omega) (by decide)
  refine At2.walk hp hA (cuts := cuts) (jt := jt) w76 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ (stop_leaf hA rfl hm chk_76.1 (stop_608 hp) hpc).mono fun _ h ↦ .inl h,
      fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have h34 : g 34 ≠ 0 := of_decide_eq_false (var_test.symm.trans hc.2.1)
    have h16 : 16 < y.w := by
      have h1 : (!(SBool.cmp .ult .W64 lessS (.lit 16)).eval (h76.envAt k g st.data)) = true := hc.1
      rw [hc16, Bool.not_eq_true', decide_eq_false_iff_not] at h1
      omega
    refine .done _ (.inr (.inl ⟨_, hy.edge hA (B := h98) (t := []) (t' := []) rfl rfl hB hm hpc chk_76.2.1 (by decide) rfl
      (by decide) (by decide) (by decide) noWin (fresh0 rfl) (fun q hq ↦ by cases hq)
      ⟨⟨⟨⟨hB.next (by decide), h36, h30, hm.df.trans hdf⟩, h31, hext⟩, hw2, h0, h34, hlen, ?_⟩, h16, hls⟩⟩))
    exact (h h34).leaf (hm.kept_ro hA.wf) (hy.leaf0 hA rfl hB hm (lim := LF) (by decide) (edge_within chk_76.2.1))
  · have h34 : g 34 ≠ 0 := of_decide_eq_false (var_test.symm.trans hc.2.1)
    have hrt := (h h34).leaf (hm.kept_ro hA.wf)
      (hy.leaf0 hA rfl hB hm (lim := LF) (by decide) (edge_within chk_76.2.2))
    have hB' : BaseG y (gOf σ171a (h76.envAt k g st.data)) := hB.next (by decide)
    have e49 : gOf σ171a (h76.envAt k g st.data) 49 = gOf σ171a (h76.envAt k g st.data) 48 + BitVec.ofNat 64 8 :=
      add_eval.trans (BitVec.add_comm _ _)
    have e48 : gOf σ171a (h76.envAt k g st.data) 48 = g 34 + BitVec.ofNat 64 (16 * 0) := (BitVec.add_zero _).symm
    refine .done _ (.inr (.inr ⟨_, hy.edge hA (B := h171) (t := []) (t' := [(48, 16)]) rfl rfl hB hm hpc chk_76.2.2
      (by decide) rfl (by decide) (by decide) (by decide) noWin
      (hy.freshWin (B := h171) rfl (by decide) (by decide) hB' hrt (slot_mem h0) (o := 0) (by show 0 + 16 ≤ 16 * y.w; omega) e48)
      (winAlias (c := h171) (o := 8) rfl rfl e49)
      ⟨⟨⟨⟨hB', h36, h30, hm.df.trans hdf⟩, h31, hext⟩, hw2, h0, h34, hlen, hrt⟩, h0, e48, e49,
        (BitVec.add_zero _).symm, add_eval.trans hw2, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩⟩))

/-- **Before the vector loop.** -/
theorem h98_step (hp : Placed code k) (hy : Ok y)
    (hA : At2 k y.x.m0 224 y.x.Out (Hx y) h98 (P98 y) g st (rtRel y.x.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k y.x.m0 224 y.x.Out (Hx y) h121 (P121 y 0) g' st' (rtRel y.x.own)) st := by
  obtain ⟨⟨⟨⟨hB, h36, h30, hdf⟩, h31, hext⟩, hw2, h0, h34, h39, hrt⟩, h16, h58⟩ := hA.p
  have hw := hy.w_lt
  obtain ⟨-, v2, -⟩ := vecN_ok h16
  have hv := vec_eval (env := h98.envAt k g st.data) h58 h16 (by omega)
  refine At2.walk hp hA (cuts := cuts) (jt := jt) w98 ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hrt1 := hrt.leaf (hm.kept_ro hA.wf) (hy.leaf0 hA rfl hB hm (lim := []) (by decide) (edge_within chk_98))
  have hB' : BaseG y (gOf σ121a (h98.envAt k g st.data)) := hB.next (by decide)
  have e49 : gOf σ121a (h98.envAt k g st.data) 49 = gOf σ121a (h98.envAt k g st.data) 48 + BitVec.ofNat 64 192 :=
    add_eval.trans (BitVec.add_comm _ _)
  have e48 : gOf σ121a (h98.envAt k g st.data) 48 = g 34 + BitVec.ofNat 64 (16 * 0) := (BitVec.add_zero _).symm
  refine .done _ ⟨_, hy.edge hA (B := h121) (t := []) (t' := [(48, 256)]) rfl rfl hB hm hpc chk_98
    (by decide) rfl (by decide) (by decide) (by decide) noWin
    (hy.freshWin (B := h121) rfl (by decide) (by decide) hB' hrt1 (slot_mem h0) (o := 0) (by show 0 + 256 ≤ 16 * y.w; omega) e48)
    (winAlias (c := h121) (o := 192) rfl rfl e49)
    ⟨⟨⟨⟨hB', h36, h30, hm.df.trans hdf⟩, h31, hext⟩, hw2, h0, h34, h39, hrt1⟩, h16, hv, ⟨rfl, by omega⟩, e48, e49,
      fun l hl ↦ ?_, hv, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩⟩
  match l, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

/-- **An iteration of the vector loop.** -/
theorem h121_step (hp : Placed code k) (hy : Ok y) {i : Nat}
    (hA : At2 k y.x.m0 224 y.x.Out (Hx y) h121 (P121 y i) g st (rtRel y.x.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k y.x.m0 224 y.x.Out (Hx y) h121 (P121 y (i + 16)) g' st' (rtRel y.x.own)) ∨
        ∃ g', At2 k y.x.m0 224 y.x.Out (Hx y) h171 (P171 y (vecN y.w)) g' st' (rtRel y.x.own)) st := by
  obtain ⟨⟨⟨⟨hB, h36, h30, hdf⟩, h31, hext⟩, hw2, h0, h34, h39, hrt⟩, h16, h55, ⟨hi1, hi2⟩, h48, h49, hl4, h54, hs⟩ := hA.p
  have hw := hy.w_lt
  obtain ⟨v1, v2, v3⟩ := vecN_ok h16
  have hin : i + 16 ≤ y.w := by omega
  have h54' : (Sym.bin .add .W64 (.lit 18446744073709551600) (.var 54)).eval (h121.envAt k g st.data) =
      BitVec.ofNat 64 (vecN y.w - (i + 16)) := by
    rw [add_eval, lit_eval, show (Sym.var 54).eval (h121.envAt k g st.data) = _ from h54, ← BitVec.ofNat_add,
      ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hc := eq_eval (env := h121.envAt k g st.data) (b := .lit 0) (B := 0) h54' rfl (by omega) (by decide)
  have wr : ∀ {S : SState}, S ∈ [w121.S0, w121.S1] → ∀ q < 16, ∃ a b,
      (∀ j < 8, findWrite 11 (16 * q + j) S.mem = some (a, j)) ∧
      (∀ j < 8, findWrite 11 (16 * q + 8 + j) S.mem = some (b, j)) ∧
      a.eval (h121.envAt k g st.data) = g 33 + BitVec.ofNat 64 (102400 * (i + q)) ∧
      b.eval (h121.envAt k g st.data) = BitVec.ofNat 64 (12800 * y.w) := fun hS q hq ↦
    ⟨slotS q, lenQ q, fun j hj ↦ (mem_121 _ hS q hq j hj).1, fun j hj ↦ (mem_121 _ hS q hq j hj).2,
      slot_eval (env := h121.envAt k g st.data) hl4 h39 q⟩
  refine At2.walk hp hA (cuts := cuts) (jt := jt) w121 ⟨trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc1, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc1, hpc⟩ ↦ ?_, trivial⟩
  · have h1 : (!(SBool.cmp .eq .W64 _ (.lit 0)).eval (h121.envAt k g st.data)) = true := hc1.1
    rw [hc, Bool.not_eq_true', decide_eq_false_iff_not] at h1
    obtain ⟨hrt1, hs1⟩ := hy.slotsWrite hA (n := 16) rfl hB hm (lim := LV) (by decide) (edge_within chk_121.1) h0 hin h48
      hrt hs (wr List.mem_cons_self)
    have hB' : BaseG y (gOf σ121 (h121.envAt k g st.data)) := hB.next (by decide)
    have e48 : gOf σ121 (h121.envAt k g st.data) 48 = g 34 + BitVec.ofNat 64 (16 * (i + 16)) := by
      refine (add_eval (a := .lit 256) (b := .var 48)).trans ?_
      show BitVec.ofNat 64 256 + g 48 = _
      rw [h48]
      exact bump (by omega)
    have e49 : gOf σ121 (h121.envAt k g st.data) 49 = gOf σ121 (h121.envAt k g st.data) 48 + BitVec.ofNat 64 192 := by
      refine (add_eval (a := .lit 256) (b := .var 49)).trans ?_
      rw [e48]
      show BitVec.ofNat 64 256 + g 49 = _
      rw [h49, h48, add_add, add_add]
      exact bump (by omega)
    refine .done _ (.inl ⟨_, hy.edge hA (B := h121) (t := [(48, 256)]) (t' := [(48, 256)]) rfl rfl hB hm hpc chk_121.1
      (by decide) rfl (by decide) (by decide) (by decide) (winOut (n := 16) hrt h0 hin h48)
      (hy.freshWin (B := h121) rfl (by decide) (by decide) hB' hrt1 (slot_mem h0) (o := 16 * (i + 16))
        (by show _ + 256 ≤ 16 * y.w; omega) e48)
      (winAlias (c := h121) (o := 192) rfl rfl e49)
      ⟨⟨⟨⟨hB', h36, h30, hm.df.trans hdf⟩, h31, hext⟩, hw2, h0, h34, h39, hrt1⟩, h16, h55, ⟨by omega, by omega⟩,
        e48, e49, fun l hl ↦ ?_, h54', hs1⟩⟩)
    have e : ∀ l < 4, gOf σ121 (h121.envAt k g st.data) (50 + l) = BitVec.ofNat 64 16 + g (50 + l) := fun l hl ↦ by
      match l, hl with
      | 0, _ => exact add_eval
      | 1, _ => exact add_eval
      | 2, _ => exact add_eval
      | 3, _ => exact add_eval
    rw [e l hl, hl4 l hl, ← BitVec.ofNat_add]
    congr 1; omega
  · have h1 : (!(SBool.cmp .eq .W64 _ (.lit 0)).eval (h121.envAt k g st.data)) = false := hc1.1
    rw [hc, Bool.not_eq_false', decide_eq_true_eq] at h1
    have hiv : i + 16 = vecN y.w := by omega
    obtain ⟨hrt1, hs1⟩ := hy.slotsWrite hA (n := 16) rfl hB hm (lim := LV) (by decide) (edge_within chk_121.2) h0 hin h48
      hrt hs (wr (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
    rw [hiv] at hs1
    have hB' : BaseG y (gOf σ171b (h121.envAt k g st.data)) := hB.next (by decide)
    have e55 : (Sym.var 55).eval (h121.envAt k g st.data) = BitVec.ofNat 64 (vecN y.w) := h55
    have e48 : gOf σ171b (h121.envAt k g st.data) 48 = g 34 + BitVec.ofNat 64 (16 * vecN y.w) := by
      refine (add_eval (a := .var 34) (b := .bin .shl .W64 (.var 55) (.lit 4))).trans ?_
      rw [shl_eval (by decide), e55, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
      rfl
    have e49 : gOf σ171b (h121.envAt k g st.data) 49 = gOf σ171b (h121.envAt k g st.data) 48 + BitVec.ofNat 64 8 :=
      add_eval.trans (BitVec.add_comm _ _)
    refine .done _ (.inr ⟨_, hy.edge hA (B := h171) (t := [(48, 256)]) (t' := [(48, 16)]) rfl rfl hB hm hpc chk_121.2
      (by decide) rfl (by decide) (by decide) (by decide) (winOut (n := 16) hrt h0 hin h48)
      (hy.freshWin (B := h171) rfl (by decide) (by decide) hB' hrt1 (slot_mem h0) (o := 16 * vecN y.w)
        (by show _ + 16 ≤ 16 * y.w; omega) e48)
      (winAlias (c := h171) (o := 8) rfl rfl e49)
      ⟨⟨⟨⟨hB', h36, h30, hm.df.trans hdf⟩, h31, hext⟩, hw2, h0, h34, h39, hrt1⟩, v3, e48, e49, ?_, ?_, hs1⟩⟩)
    · refine (add_eval (a := .var 33) (b := .bin .mul .W64 (.var 55) (.lit 102400))).trans ?_
      rw [mul_eval, e55, lit_eval, ← BitVec.ofNat_mul, Nat.mul_comm]
      rfl
    · refine (sub_eval (a := .bin .add .W64 (.var 37) (.var 38)) (b := .var 55)).trans ?_
      rw [add_eval, e55]
      show g 37 + g 38 - _ = _
      rw [hw2, ← BitVec.toNat_inj, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega

/-- **The vector loop.** -/
theorem vec_loop (hp : Placed code k) (hy : Ok y) : ∀ (n i : Nat) (g : Nat → BitVec 64) (st : MachineState),
    vecN y.w - i ≤ n → At2 k y.x.m0 224 y.x.Out (Hx y) h121 (P121 y i) g st (rtRel y.x.own) →
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k y.x.m0 224 y.x.Out (Hx y) h171 (P171 y (vecN y.w)) g' st' (rtRel y.x.own)) st
  | 0, i, _, _, hn, hA => by
    have := hA.p.2.2.2.1.2; omega
  | n + 1, i, _, _, hn, hA => (h121_step hp hy hA).bind fun _ h ↦ h.elim
      (fun ⟨_, h⟩ ↦ vec_loop hp hy n (i + 16) _ _ (by omega) h) fun h ↦ .done _ h

/-- **An iteration of the scalar loop.** -/
theorem h171_step (hp : Placed code k) (hy : Ok y) {i : Nat}
    (hA : At2 k y.x.m0 224 y.x.Out (Hx y) h171 (P171 y i) g st (rtRel y.x.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k y.x.m0 224 y.x.Out (Hx y) h171 (P171 y (i + 1)) g' st' (rtRel y.x.own)) ∨
        ∃ g', At2 k y.x.m0 224 y.x.Out (Hx y) h181 (P181 y) g' st' (rtRel y.x.own)) st := by
  obtain ⟨⟨⟨⟨hB, h36, h30, hdf⟩, h31, hext⟩, hw2, h0, h34, h39, hrt⟩, hi, h48, h49, h56, h57, hs⟩ := hA.p
  have hw := hy.w_lt
  have h57' : (Sym.bin .sub .W64 (.var 57) (.lit 1)).eval (h171.envAt k g st.data) = BitVec.ofNat 64 (y.w - (i + 1)) := by
    rw [sub_eval, lit_eval, show (Sym.var 57).eval (h171.envAt k g st.data) = _ from h57, ← BitVec.toNat_inj,
      BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hc := eq_eval (env := h171.envAt k g st.data) (b := .lit 0) (B := 0) h57' rfl (by omega) (by decide)
  have wr : ∀ {S : SState}, S ∈ [w171.S1, w171.S2] → ∀ q < 1, ∃ a b,
      (∀ j < 8, findWrite 11 (16 * q + j) S.mem = some (a, j)) ∧
      (∀ j < 8, findWrite 11 (16 * q + 8 + j) S.mem = some (b, j)) ∧
      a.eval (h171.envAt k g st.data) = g 33 + BitVec.ofNat 64 (102400 * (i + q)) ∧
      b.eval (h171.envAt k g st.data) = BitVec.ofNat 64 (12800 * y.w) := fun hS q hq ↦ by
    obtain rfl : q = 0 := by omega
    exact ⟨.var 56, .var 39, fun j hj ↦ (mem_171 _ hS j hj).1, fun j hj ↦ (mem_171 _ hS j hj).2, h56, h39⟩
  refine At2.walk hp hA (cuts := cuts) (jt := jt) w171 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st1 ⟨_, hc1, _⟩ ↦ ?_, fun st1 ⟨hm, hc1, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc1, hpc⟩ ↦ ?_, trivial⟩
  · have h : g 57 = 0 := of_decide_eq_true (var_test.symm.trans hc1.1)
    rw [h57, ← BitVec.toNat_inj, BitVec.toNat_ofNat, show (0 : BitVec 64).toNat = 0 from rfl] at h
    omega
  · have h1 : (!(SBool.cmp .eq .W64 _ (.lit 0)).eval (h171.envAt k g st.data)) = true := hc1.1
    rw [hc, Bool.not_eq_true', decide_eq_false_iff_not] at h1
    obtain ⟨hrt1, hs1⟩ := hy.slotsWrite hA (n := 1) rfl hB hm (lim := LS) (by decide) (edge_within chk_171.1) h0 (by omega) h48
      hrt hs (wr List.mem_cons_self)
    have hB' : BaseG y (gOf σ171 (h171.envAt k g st.data)) := hB.next (by decide)
    have e48 : gOf σ171 (h171.envAt k g st.data) 48 = g 34 + BitVec.ofNat 64 (16 * (i + 1)) := by
      refine (add_eval (a := .lit 16) (b := .var 48)).trans ?_
      show BitVec.ofNat 64 16 + g 48 = _
      rw [h48]
      exact bump (by omega)
    have e49 : gOf σ171 (h171.envAt k g st.data) 49 = gOf σ171 (h171.envAt k g st.data) 48 + BitVec.ofNat 64 8 := by
      refine (add_eval (a := .lit 16) (b := .var 49)).trans ?_
      rw [e48]
      show BitVec.ofNat 64 16 + g 49 = _
      rw [h49, h48, add_add, add_add]
      exact bump (by omega)
    refine .done _ (.inl ⟨_, hy.edge hA (B := h171) (t := [(48, 16)]) (t' := [(48, 16)]) rfl rfl hB hm hpc chk_171.1
      (by decide) rfl (by decide) (by decide) (by decide) (winOut (n := 1) hrt h0 (by omega) h48)
      (hy.freshWin (B := h171) rfl (by decide) (by decide) hB' hrt1 (slot_mem h0) (o := 16 * (i + 1))
        (by show _ + 16 ≤ 16 * y.w; omega) e48)
      (winAlias (c := h171) (o := 8) rfl rfl e49)
      ⟨⟨⟨⟨hB', h36, h30, hm.df.trans hdf⟩, h31, hext⟩, hw2, h0, h34, h39, hrt1⟩, by omega, e48, e49, ?_, h57', hs1⟩⟩)
    refine (add_eval (a := .lit 102400) (b := .var 56)).trans ?_
    show BitVec.ofNat 64 102400 + g 56 = _
    rw [h56]
    exact bump (by omega)
  · have h1 : (!(SBool.cmp .eq .W64 _ (.lit 0)).eval (h171.envAt k g st.data)) = false := hc1.1
    rw [hc, Bool.not_eq_false', decide_eq_true_eq] at h1
    obtain ⟨hrt1, hs1⟩ := hy.slotsWrite hA (n := 1) rfl hB hm (lim := LS) (by decide) (edge_within chk_171.2) h0 (by omega) h48
      hrt hs (wr (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
    rw [show i + 1 = y.w by omega] at hs1
    exact .done _ (.inr ⟨_, hy.edge hA (B := h181) (t := [(48, 16)]) (t' := []) rfl rfl hB hm hpc chk_171.2
      (by decide) rfl (by decide) (by decide) (by decide) (winOut (n := 1) hrt h0 (by omega) h48) (fresh0 rfl)
      (fun q hq ↦ by cases hq)
      ⟨⟨⟨hB.next (by decide), h36, h30, hm.df.trans hdf⟩, h31, hext⟩, h30, fun _ ↦ h34, hrt1, hs1⟩⟩)

/-- **The scalar loop.** -/
theorem scal_loop (hp : Placed code k) (hy : Ok y) : ∀ (n i : Nat) (g : Nat → BitVec 64) (st : MachineState),
    y.w - i ≤ n → At2 k y.x.m0 224 y.x.Out (Hx y) h171 (P171 y i) g st (rtRel y.x.own) →
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k y.x.m0 224 y.x.Out (Hx y) h181 (P181 y) g' st' (rtRel y.x.own)) st
  | 0, i, _, _, hn, hA => by
    have := hA.p.2.1; omega
  | n + 1, i, _, _, hn, hA => (h171_step hp hy hA).bind fun _ h ↦ h.elim
      (fun ⟨_, h⟩ ↦ scal_loop hp hy n (i + 1) _ _ (by omega) h) fun h ↦ .done _ h

end

end

end ProverAsm.Witness.X64.FromCommitted.Head
