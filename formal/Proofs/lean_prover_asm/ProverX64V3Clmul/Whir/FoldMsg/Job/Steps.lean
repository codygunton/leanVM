module

public import ProverX64V3Clmul.Whir.FoldMsg.Job.Call
public import ProverX64V3Clmul.Whir.AdjacentDots.Terms
import all ProverX64V3Clmul.Whir.FoldMsg.Job.State
import all ProverX64V3Clmul.Whir.FoldMsg.Job.Checks
import all ProverX64V3Clmul.Whir.FoldMsg.Job.Walks

/-!
# `fold_and_msg_lsb`'s claim closure: one task, and the return (x86-64)

- `nextJ`: an edge between two cuts; `divide`: a division of the buffers' length by the chunks';
- `s77`, `sQ1`, `sQ2`, `s61`: a task, from its head over the two divisions and the call to the next head or the claim's end; `turn`: **one task**; `leave`: **the return**.
-/

namespace ProverX64V3Clmul.Whir.FoldMsg.Job

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE LeanVM.Parameters
open ProverX64V3Clmul.Whir.AdjacentDots ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.Whir.RoundMsg (tasksN taskU total full slotVal)
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift)
open ProverX64V3Clmul.KeccakGkr.RowsSums (Sums sumsByte sumsByte_eq accW noH num_eq nv_lit nv_add nv_eq pv_add pv_zero edgeC)

set_option Elab.async false

theorem divs : ∀ s b : Bool, WhirAccumulateMsgChunksClosure1.code[(cD s b).i]? = some (divDir (if b then .W32 else .W64) (if s then .r9 else .rcx)) ∧
    stFree (some 95) (cD s b).S = true ∧ stFree (some 96) (cD s b).S = true ∧ (cD s b).S.reg .rdx = some (.lit 0) ∧ (cD s b).S.reg .rax = some (divd b) ∧
      (cD s b).S.reg (if s then .r9 else .rcx) = some (.lit 2048) ∧ (cQ s b).i = (cD s b).i + 1 := by decide +kernel

theorem only8 : (∀ q ∈ dirtyF, q.1 = 0 ∨ q.1 = 8) ∧ ∀ q ∈ dirtyS, q.1 = 0 ∨ q.1 = 8 := by decide

variable [Host] {E : FoldEnv} {F G : ℕ → F192} {r : F192} {S Sm : Nat} {B : BitVec 64 → Prop} {e : DataMem} {tb : BitVec 64} {c : Claim} {m : MachineData} {k kt : Nat}
  {tr : MachineState → (MachineState → Prop) → Prop} {C : X64.Conf}

/-- **An edge**: what the next cut keeps, and where the code wrote. -/
theorem nextJ (h : Hyp E F G r S Sm B e tb c m) {A' B' : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m 256 (cl E F G r S tb c m).Out noH A' P g st) (hP : Pb E F G r S tb c m g st.data) {T : SState} (hm : Match (A'.envAt k g st.data) T st1.data)
    (hpc : st1.pc = Host.addrOf (k + B'.i)) {σ : List (Nat × Sym)} {lim lf : List (Nat × Nat × Nat)} (hok : edgeC σ A' B' 9 T lim lf [(slotA, 8, 0)] = true)
    (hl : limC 256 A' lim lf = true) (hσ : highC σ = true) (h8 : ∀ q ∈ lim, q.1 = 0 ∨ q.1 = 8) (hRA : Slots.regsC 256 A' rosJ wosJ = true) (hRB : Slots.regsC 256 B' rosJ wosJ = true)
    (hrA : A'.rs = rsJ) (hrB : B'.rs = rsJ) :
    Pb E F G r S tb c m (gOf σ (A'.envAt k g st.data)) st1.data ∧ SameOutside st.data.dmem st1.data.dmem (fun q ↦ E.slotV c.worker q ∨ scratch m S q) ∧
      ∀ P' : (Nat → BitVec 64) → MachineData → Prop, P' (gOf σ (A'.envAt k g st.data)) st1.data →
        At2 k m 256 (cl E F G r S tb c m).Out noH B' P' (gOf σ (A'.envAt k g st.data)) st1 := by
  have hlow : ∀ j < 50, gOf σ (A'.envAt k g st.data) j = gJ E tb c m j := fun j hj ↦ (gOf_low hσ hj).trans (hP.low j hj)
  have hR := h.regs hP.low hRA
  obtain ⟨hK, hS⟩ := leafX h.good hA hR hm (edgeC_low hok).1 hl
  refine ⟨⟨hK hP.keep, hlow⟩, hS.mono fun q hq ↦ hq.elim .inr fun ⟨p, hp, h0, v, n, hv, hq⟩ ↦ .inl ?_, fun P' hP' ↦ edgeX h.good hA hR hm hpc hok hl (h.regs hlow hRB) (slot_al hrB hlow) hP'⟩
  have e8 : p.1 = 8 := (h8 p hp).resolve_left (by omega)
  rw [e8, hrA] at hv
  obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some.inj (show some (26, 104) = some (v, n) from hv))
  rw [← e1, ← e2, hP.low 26 (by decide)] at hq
  exact hq

theorem Pc.next {d0 : DataMem} {t : Nat} {g g' : Nat → BitVec 64} {d d' : MachineData} (hP : Pc E F G r S tb c m d0 t g d) (h : Pb E F G r S tb c m g' d')
    (hs : SameOutside d.dmem d'.dmem (fun q ↦ E.slotV c.worker q ∨ scratch m S q)) : Pc E F G r S tb c m d0 t g' d' :=
  ⟨h, fun q hq ↦ (hs q fun hn ↦ hq (hn.imp_left .inl)).trans (hP.chg q hq)⟩

/-- **A division** of the buffers' length by `2048`. -/
theorem divide (hp : Placed WhirAccumulateMsgChunksClosure1.code k) (h : Hyp E F G r S Sm B e tb c m) (hl : Lift tr (cl E F G r S tb c m).Rd (cl E F G r S tb c m).Wr) {s b : Bool}
    (h32 : b = true → E.half < 2 ^ 32) {d0 : DataMem} {t : Nat} {Q : (Nat → BitVec 64) → Prop} (hQ : ∀ g j v, 95 ≤ j → Q g → Q (setG g j v)) {st : MachineState}
    (hA : AtM k (cl E F G r S tb c m) (cD s b) (fun g d ↦ Pc E F G r S tb c m d0 t g d ∧ Q g) st) :
    Eventually tr (AtM k (cl E F G r S tb c m) (cQ s b) fun g d ↦ Pc E F G r S tb c m d0 t g d ∧ Q g ∧ g 95 = BitVec.ofNat 64 (E.half / 2048) ∧ g 96 = BitVec.ofNat 64 (E.half % 2048)) st := by
  obtain ⟨g, hA⟩ := hA
  obtain ⟨hd, f95, f96, rdx, rax, rr, hi⟩ := divs s b
  have hn : E.half < 2 ^ 64 := by have := h.nums.1; omega
  have hrs : ∀ j, 95 ≤ j → ∀ p ∈ (cD s b).rs, p.1 ≠ j := fun j hj p hp ↦ by
    have : ∀ p ∈ rsJ, p.1 < 95 := by decide
    have := this p hp
    omega
  have hset : ∀ {g : Nat → BitVec 64} {d : MachineData} {j : Nat} {v : BitVec 64}, 95 ≤ j → Pc E F G r S tb c m d0 t g d ∧ Q g → Pc E F G r S tb c m d0 t (setG g j v) d ∧ Q (setG g j v) :=
    fun hj hP ↦ ⟨⟨⟨hP.1.keep, fun i hi ↦ (setG_ne (by omega)).trans (hP.1.low i hi)⟩, hP.1.chg⟩, hQ _ _ _ hj hP.2⟩
  have h1 := hA.update (P := fun g d ↦ Pc E F G r S tb c m d0 t g d ∧ Q g) (j := 95) (x := BitVec.ofNat 64 (E.half / 2048)) (by decide) (hrs 95 (by decide)) f95 (fun _ ↦ Iff.rfl)
    (hset (by decide) hA.p)
  have h2 := h1.update (P := fun g d ↦ Pc E F G r S tb c m d0 t g d ∧ Q g) (j := 96) (x := BitVec.ofNat 64 (E.half % 2048)) (by decide) (hrs 96 (by decide)) f96 (fun _ ↦ Iff.rfl)
    (hset (by decide) h1.p)
  generalize hg2 : setG (setG g 95 (BitVec.ofNat 64 (E.half / 2048))) 96 (BitVec.ofNat 64 (E.half % 2048)) = g2 at h2
  have g95 : g2 95 = BitVec.ofNat 64 (E.half / 2048) := by rw [← hg2]; exact (setG_ne (show (95 : Nat) ≠ 96 by decide)).trans setG_eq
  have g96 : g2 96 = BitVec.ofNat 64 (E.half % 2048) := by rw [← hg2]; exact setG_eq
  have g33 : g2 33 = BitVec.ofNat 64 E.half := h2.p.1.low 33 (by decide)
  obtain ⟨d, pc⟩ := st
  have hpc : pc = Host.addrOf (k + (cD s b).i) := hA.pc
  subst hpc
  have vr : d.regs.get64 (if s then .r9 else .rcx) = BitVec.ofNat 64 2048 := h2.m.regs _ _ rr
  have vx : d.regs.get64 .rdx = BitVec.ofNat 64 0 := h2.m.regs _ _ rdx
  have vlow : (low (if b then .W32 else .W64) (d.regs.get64 (if s then .r9 else .rcx))).toNat = 2048 := by rw [vr]; cases b <;> rfl
  have vax : (low (if b then .W32 else .W64) (d.regs.get64 .rax)).toNat = E.half := by
    rw [h2.m.regs _ _ rax]
    cases b with
    | true =>
      show (low .W32 (UnOp.apply .trunc .W32 (g2 33))).toNat = _
      rw [g33]
      have := h32 rfl
      simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    | false =>
      show (low .W64 (g2 33)).toNat = _
      rw [g33, low_W64, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn
  refine Eventually.thenR hl (step_divAcc (i := 95) (j := 96) (w := if b then .W32 else .W64) (by cases b <;> simp) (placed_infix hp hd) h2.m
    (by rw [vx]; cases b <;> rfl) (fun e ↦ by rw [e] at vlow; cases b <;> exact absurd vlow (by decide)) ?_ ?_) fun st1 ⟨hpc1, hm1⟩ ↦ ?_
  · rw [udivW, vax, vlow]; exact g95
  · rw [umodW, vax, vlow]; exact g96
  · obtain ⟨n1, n2, n3⟩ := nextJ h h2 h2.p.1.toPb hm1 (B' := cQ s b) (by rw [hpc1, hi, Nat.add_assoc]) (kD s b) (by rfl) (by rfl) (fun q hq ↦ by cases hq) (regsD s b) (regsQ s b) rfl rfl
    exact .done _ ⟨_, n3 _ ⟨h2.p.1.next n1 n2, h2.p.2, g95, g96⟩⟩

omit [Host] in
theorem hd_set {t j : Nat} {g : Nat → BitVec 64} {v : BitVec 64} (hj : 95 ≤ j) (h : Hd E F G r c m t g) : Hd E F G r c m t (setG g j v) :=
  ⟨(setG_ne (by omega)).trans h.g50, (setG_ne (by omega)).trans h.g73, fun i hi ↦ (setG_ne (by omega)).trans (h.acc i hi)⟩

/-- **To the first division.** -/
theorem s77 (hp : Placed WhirAccumulateMsgChunksClosure1.code k) (h : Hyp E F G r S Sm B e tb c m) (hl : Lift tr (cl E F G r S tb c m).Rd (cl E F G r S tb c m).Wr) {d0 : DataMem} {t : Nat}
    {st : MachineState} (hA : AtM k (cl E F G r S tb c m) c77 (fun g d ↦ Pc E F G r S tb c m d0 t g d ∧ Hd E F G r c m t g) st) :
    Eventually tr (fun st' ↦ ∃ b : Bool, (b = true → E.half < 2 ^ 32) ∧ AtM k (cl E F G r S tb c m) (cD false b) (fun g d ↦ Pc E F G r S tb c m d0 t g d ∧ Hd E F G r c m t g) st') st := by
  obtain ⟨g, hA⟩ := hA
  obtain ⟨hP, hH⟩ := hA.p
  have hR := h.regs hP.low regs77
  have v33 : (c77.envAt k g st.data).vars 33 = BitVec.ofNat 64 E.half := hP.low 33 (by decide)
  have go : ∀ b, (b = true → E.half < 2 ^ 32) → ∀ {st1 : MachineState}, Match (c77.envAt k g st.data) (T1 b) st1.data → st1.pc = Host.addrOf (k + (cD false b).i) →
      ∃ b : Bool, (b = true → E.half < 2 ^ 32) ∧ AtM k (cl E F G r S tb c m) (cD false b) (fun g d ↦ Pc E F G r S tb c m d0 t g d ∧ Hd E F G r c m t g) st1 := fun b hb st1 hm hpc ↦ by
    obtain ⟨n1, n2, n3⟩ := nextJ h hA hP.toPb hm hpc (k1 b) limF.1 (by rfl) only8.1 regs77 (regsD false b) rfl rfl
    exact ⟨b, hb, _, n3 _ ⟨hP.next n1 n2, hH⟩⟩
  refine At2.walkR hl hp hA (hR.cutIn h.good hA.fixed) w77 ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩
  · rintro st1 ⟨hm, hc, hpc⟩
    exact .done _ (go true (fun _ ↦ small_ev v33 (by have := h.nums.1; omega) hc.1) hm hpc)
  · rintro st1 ⟨hm, -, hpc⟩
    exact .done _ (go false (fun e ↦ by cases e) hm hpc)

/-- **Between the divisions**: the task's elements and its first output. -/
theorem sQ1 (hp : Placed WhirAccumulateMsgChunksClosure1.code k) (h : Hyp E F G r S Sm B e tb c m) (hl : Lift tr (cl E F G r S tb c m).Rd (cl E F G r S tb c m).Wr) {d0 : DataMem} {t : Nat}
    (ht : t < c.stop) {b : Bool} {st : MachineState} (hA : AtM k (cl E F G r S tb c m) (cQ false b) (fun g d ↦ Pc E F G r S tb c m d0 t g d ∧ Hd E F G r c m t g ∧
      g 95 = BitVec.ofNat 64 (E.half / 2048) ∧ g 96 = BitVec.ofNat 64 (E.half % 2048)) st) :
    Eventually tr (fun st' ↦ ∃ b : Bool, (b = true → E.half < 2 ^ 32) ∧ AtM k (cl E F G r S tb c m) (cD true b) (fun g d ↦ Pc E F G r S tb c m d0 t g d ∧ Tk E F G r c m t g) st') st := by
  obtain ⟨g, hA⟩ := hA
  obtain ⟨hP, hH, g95, g96⟩ := hA.p
  have hR := h.regs hP.low (regsQ false b)
  have h48 := h.nums.1
  have htn := h.nums.2.2 t ht
  have v33 : ((cQ false b).envAt k g st.data).vars 33 = BitVec.ofNat 64 E.half := hP.low 33 (by decide)
  have v34 : (Sym.var 34).eval ((cQ false b).envAt k g st.data) = E.fo := hP.low 34 (by decide)
  have v50 : ((cQ false b).envAt k g st.data).vars 50 = BitVec.ofNat 64 t := hH.g50
  have hin : inS.eval ((cQ false b).envAt k g st.data) = true := in_ev g95 g96 v50 htn (by omega)
  have hnin : (SBool.not inS).eval ((cQ false b).envAt k g st.data) = false := by show (!inS.eval _) = false; rw [hin]; rfl
  have go : ∀ b', (b' = true → E.half < 2 ^ 32) → ∀ {st1 : MachineState}, Match ((cQ false b).envAt k g st.data) (T2 b b') st1.data → st1.pc = Host.addrOf (k + (cD true b').i) →
      ∃ b : Bool, (b = true → E.half < 2 ^ 32) ∧ AtM k (cl E F G r S tb c m) (cD true b) (fun g d ↦ Pc E F G r S tb c m d0 t g d ∧ Tk E F G r c m t g) st1 := fun b' hb st1 hm hpc ↦ by
    have hv := v2 b b'
    simp only [Bool.and_eq_true] at hv
    obtain ⟨n1, n2, n3⟩ := nextJ h hA hP.toPb hm hpc (k2 b b') (limF.2.1 false b) hv.1.1 only8.1 (regsQ false b) (regsD true b') rfl rfl
    refine ⟨b', hb, _, n3 _ ⟨hP.next n1 n2, ⟨(valsC_get hv.1.2 (s := .var 50) (by simp)).trans v50, (valsC_get hv.1.2 (s := .var 73) (by simp)).trans hH.g73,
      fun i hi ↦ (accC_get hv.2 hi).trans (hH.acc i hi)⟩, (valsC_get hv.1.2 (s := numS) (by simp)).trans (num_ev v50 v33 (part_pos htn) (by omega)),
      (valsC_get hv.1.2 (s := add (.var 34) bytS) (by simp)).trans ((pv_add (pv_zero v34) (ofs_ev v50).2).trans (by rw [Nat.zero_add]; rfl))⟩⟩
  cases b
  · refine At2.walkR hl hp hA (hR.cutIn h.good hA.fixed) wQff ⟨trivial, trivial, trivial, trivial, trivial⟩ ⟨?_, ?_, ?_, ?_, trivial⟩
    · rintro st1 ⟨-, hc, -⟩; exact absurd (hnin.symm.trans hc.2.1) (by decide)
    · rintro st1 ⟨-, hc, -⟩; exact absurd (hnin.symm.trans hc.2.1) (by decide)
    · rintro st1 ⟨hm, hc, hpc⟩; exact .done _ (go true (fun _ ↦ small_ev v33 (by omega) hc.1) hm hpc)
    · rintro st1 ⟨hm, -, hpc⟩; exact .done _ (go false (fun e ↦ by cases e) hm hpc)
  · refine At2.walkR hl hp hA (hR.cutIn h.good hA.fixed) wQft ⟨trivial, trivial, trivial, trivial, trivial⟩ ⟨?_, ?_, ?_, ?_, trivial⟩
    · rintro st1 ⟨hm, hc, hpc⟩; exact .done _ (go true (fun _ ↦ small_ev v33 (by omega) hc.1) hm hpc)
    · rintro st1 ⟨hm, -, hpc⟩; exact .done _ (go false (fun e ↦ by cases e) hm hpc)
    · rintro st1 ⟨-, hc, -⟩; exact absurd (hin.symm.trans hc.2.1) (by decide)
    · rintro st1 ⟨-, hc, -⟩; exact absurd (hin.symm.trans hc.2.1) (by decide)

/-- **From the second division over the call.** -/
theorem sQ2 (hp : Placed WhirAccumulateMsgChunksClosure1.code k) (htask : TaskRun) (hkt : Placed FoldAndMsgLsbClosure0.code kt) (h : Hyp E F G r S Sm B e tb c m)
    (hRd : ∀ q, (cl E F G r S tb c m).Rd q → C.Rd q) (hWr : ∀ q, (cl E F G r S tb c m).Wr q → C.Wr q) (hmc : E.stream = true → X64.MemcpyR C Sm)
    (hl : Lift C.tr (cl E F G r S tb c m).Rd (cl E F G r S tb c m).Wr) {d0 : DataMem} {t : Nat} (ht : c.start ≤ t ∧ t < c.stop) {b : Bool} {st : MachineState}
    (hA : AtM k (cl E F G r S tb c m) (cQ true b) (fun g d ↦ Pc E F G r S tb c m d0 t g d ∧ Tk E F G r c m t g ∧ g 95 = BitVec.ofNat 64 (E.half / 2048) ∧ g 96 = BitVec.ofNat 64 (E.half % 2048)) st) :
    Eventually C.tr (AtM k (cl E F G r S tb c m) c61 fun g d ↦ Pc E F G r S tb c m d0 t g d ∧ Rt E F G r c m t g d.dmem) st := by
  obtain ⟨g, hA⟩ := hA
  obtain ⟨hP, hT, g95, g96⟩ := hA.p
  have hR := h.regs hP.low (regsQ true b)
  have h48 := h.nums.1
  have hin : inS.eval ((cQ true b).envAt k g st.data) = true := in_ev g95 g96 hT.g50 (h.nums.2.2 t ht.2) (by omega)
  have hA' : At2 k m 256 (cl E F G r S tb c m).Out noH (cQ true b) (fun g d ↦ Pc E F G r S tb c m d0 t g d ∧ Tk E F G r c m t g) g st := { hA with p := ⟨hP, hT⟩ }
  have go : ∀ {st1 : MachineState}, Match ((cQ true b).envAt k g st.data) (T3 b) st1.data → Stop.Ok ((cQ true b).envAt k g st.data) k st1 (.call taskSym c61.i) → _ :=
    fun hm hpc ↦ callT htask hkt h hRd hWr hmc ht hA' hm hpc
  cases b
  · refine At2.walkR hl hp hA (hR.cutIn h.good hA.fixed) wQtf ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩
    · rintro st1 ⟨hm, -, hpc⟩; exact go hm hpc
    · rintro st1 ⟨-, hc, -⟩; exact absurd (hin.symm.trans hc.1) (by decide)
  · refine At2.walkR hl hp hA (hR.cutIn h.good hA.fixed) wQtt ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩
    · rintro st1 ⟨hm, -, hpc⟩; exact go hm hpc
    · rintro st1 ⟨-, hc, -⟩; exact absurd (hin.symm.trans hc.1) (by decide)

/-- The sums with a task's. -/
theorem acc_xorJ {σ : List (Nat × Sym)} {env : Env} (hs : accC σ 60 xorS = true) {s u : Sums} (h1 : Acc env.vars 60 s) (h2 : Acc env.vars 80 u) :
    Acc (gOf σ env) 60 (sxor s u) := fun i hi ↦ by
  rw [accC_get hs hi, half_sxor, ← h1 i hi, ← h2 i hi]
  show BinOp.apply .xor .W64 (env.vars (60 + i)) (env.vars (80 + i)) = _
  simp only [BinOp.apply, low_W64, ext_W64]

/-- A cut of the claim keeps the memory. -/
theorem AtT.keep {t : Nat} {st : MachineState} (h : AtT k E F G r S tb c m t st) : Keep (cl E F G r S tb c m) st.data ∧ Kept m.dmem st.data.dmem := by
  rcases h with ⟨-, g, h⟩ | ⟨-, g, h⟩
  · exact ⟨h.p.1.keep, h.kept⟩
  · exact ⟨h.p.1.keep, h.kept⟩

/-- Between two states that keep the claim's memory, what does not change is still data memory. -/
theorem movedJ (h : Hyp E F G r S Sm B e tb c m) {d d' : DataMem} {W : BitVec 64 → Prop} (hW : ∀ q, W q → (cl E F G r S tb c m).O q) (hs : SameOutside d d' fun q ↦ W q ∨ scratch m S q)
    (hk : Kept m.dmem d') : Moved S W m d d' := by
  refine ⟨hs, fun q hq ↦ ?_⟩
  by_cases hn : W q ∨ scratch m S q
  · exact hk q (hn.elim (fun hv ↦ (h.good.own q (hW q hv)).1) fun hs ↦ LocalJob.mapped_at h.ent.stack.2.2 (LibcWitness.scratch_scratchRet hs))
  · rw [hs q hn]; exact hq

/-- **To the next task**, or to the claim's end. -/
theorem s61 (hp : Placed WhirAccumulateMsgChunksClosure1.code k) (h : Hyp E F G r S Sm B e tb c m) (hl : Lift tr (cl E F G r S tb c m).Rd (cl E F G r S tb c m).Wr) {d0 : DataMem} {t : Nat}
    (ht : c.start ≤ t ∧ t < c.stop) {st : MachineState} (hA : AtM k (cl E F G r S tb c m) c61 (fun g d ↦ Pc E F G r S tb c m d0 t g d ∧ Rt E F G r c m t g d.dmem) st) :
    Eventually tr (fun st' ↦ AtT k E F G r S tb c m (t + 1) st' ∧ Moved S (fun q ↦ E.slotV c.worker q ∨ E.P t q) m d0 st'.data.dmem ∧ E.New F G r t st'.data.dmem) st := by
  obtain ⟨g, hA⟩ := hA
  obtain ⟨hP, hT⟩ := hA.p
  have hR := h.regs hP.low regs61
  have htn := h.nums.2.2 t ht.2
  have v3 : (Sym.var 3).eval (c61.envAt k g st.data) = BitVec.ofNat 64 c.stop := (hP.low 3 (by decide)).trans (gJ_3 h)
  have hs64 : c.stop < 2 ^ 64 := h.ent.rdx ▸ (reg m .rdx).isLt
  have hc1 := nv_eq (b := .var 53) v3 hT.g53 hs64 (by omega)
  have rest : ∀ {st1 : MachineState}, AtT k E F G r S tb c m (t + 1) st1 → SameOutside st.data.dmem st1.data.dmem (fun q ↦ E.slotV c.worker q ∨ scratch m S q) →
      AtT k E F G r S tb c m (t + 1) st1 ∧ Moved S (fun q ↦ E.slotV c.worker q ∨ E.P t q) m d0 st1.data.dmem ∧ E.New F G r t st1.data.dmem := fun {st1} hat hs ↦ by
    refine ⟨hat, movedJ h (fun q hq ↦ hq.elim .inl (own_of ht)) (fun q hq ↦ (hs q fun hn ↦ hq (hn.imp_left .inl)).trans (hP.chg q hq)) hat.keep.2, ?_⟩
    exact (ok h.inp h.pl).new t htn _ _ hT.new fun q hq ↦ hs q fun hn ↦ hn.elim (((ok h.inp h.pl).own t htn q hq).2.1 _ h.ent.claim.2.2) fun hn ↦
      (h.good.own q (own_of ht hq)).2.1 (LibcWitness.scratch_scratchRet hn)
  have hsu := sumsAt_succ (E := E) (F := F) (G := G) (r := r) (m := m) ht.1
  refine At2.walkR hl hp hA (hR.cutIn h.good hA.fixed) w61 ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩
  · rintro st1 ⟨hm, hc, hpc⟩
    have hz : c.stop = t + 1 := of_decide_eq_true (hc1.symm.trans hc.1)
    have hv := vX
    simp only [Bool.and_eq_true] at hv
    obtain ⟨n1, n2, n3⟩ := nextJ (B' := c146) h hA hP.toPb hm hpc kX1 limS.2 hv.1.1 only8.2 regs61 regs146 rfl rfl
    refine .done _ (rest (.inr ⟨hz.symm, _, n3 _ ⟨n1, (valsC_get hv.1.2 (s := .var 73) (by simp)).trans hT.g73, ?_⟩⟩) n2)
    rw [hz, hsu]
    exact acc_xorJ hv.2 hT.acc hT.out
  · rintro st1 ⟨hm, hc, hpc⟩
    have hz : ¬ c.stop = t + 1 := of_decide_eq_false (hc1.symm.trans hc.1)
    have hv := vL
    simp only [Bool.and_eq_true] at hv
    obtain ⟨n1, n2, n3⟩ := nextJ (B' := c77) h hA hP.toPb hm hpc kL limS.2 hv.1.1 only8.2 regs61 regs77 rfl rfl
    refine .done _ (rest (.inl ⟨by omega, _, n3 _ ⟨n1, (valsC_get hv.1.2 (s := .var 53) (by simp)).trans hT.g53, (valsC_get hv.1.2 (s := .var 73) (by simp)).trans hT.g73, ?_⟩⟩) n2)
    rw [hsu]
    exact acc_xorJ hv.2 hT.acc hT.out

/-- **One task.** -/
public theorem turn (hp : Placed WhirAccumulateMsgChunksClosure1.code k) (htask : TaskRun) (hkt : Placed FoldAndMsgLsbClosure0.code kt) (h : Hyp E F G r S Sm B e tb c m)
    (hRd : ∀ q, (cl E F G r S tb c m).Rd q → C.Rd q) (hWr : ∀ q, (cl E F G r S tb c m).Wr q → C.Wr q) (hmc : E.stream = true → X64.MemcpyR C Sm) {t : Nat} (ht : c.start ≤ t ∧ t < c.stop)
    {st : MachineState} (hA : AtT k E F G r S tb c m t st) :
    Eventually C.tr (fun st' ↦ AtT k E F G r S tb c m (t + 1) st' ∧ Moved S (fun q ↦ E.slotV c.worker q ∨ E.P t q) m st.data.dmem st'.data.dmem ∧ E.New F G r t st'.data.dmem) st := by
  have hl : Lift C.tr (cl E F G r S tb c m).Rd (cl E F G r S tb c m).Wr := fun s P hs ↦ C.lift s P (hs.mono hRd hWr)
  rcases hA with ⟨-, g, hA⟩ | ⟨rfl, -⟩
  · have hA' : AtM k (cl E F G r S tb c m) c77 (fun g d ↦ Pc E F G r S tb c m st.data.dmem t g d ∧ Hd E F G r c m t g) st := ⟨g, { hA with p := ⟨⟨hA.p.1, .refl _ _⟩, hA.p.2⟩ }⟩
    refine (s77 hp h hl hA').bindR fun _ ⟨_, hb, h1⟩ ↦ (divide hp h hl hb (fun _ _ _ hj ↦ hd_set hj) h1).bindR fun _ h2 ↦ (sQ1 hp h hl ht.2 h2).bindR fun _ ⟨_, hb, h3⟩ ↦
      (divide hp h hl hb (fun _ _ _ hj hT ↦ ⟨hd_set hj hT.toHd, (setG_ne (by omega)).trans hT.g51, (setG_ne (by omega)).trans hT.g52⟩) h3).bindR fun _ h4 ↦
        (sQ2 hp htask hkt h hRd hWr hmc hl ht h4).bindR fun _ h5 ↦ s61 hp h hl ht h5
  · exact absurd ht.2 (Nat.lt_irrefl _)

/-- **The return**: the slot holds the claim's sums too. -/
public theorem leave (hp : Placed WhirAccumulateMsgChunksClosure1.code k) (h : Hyp E F G r S Sm B e tb c m) (hl : Lift tr (cl E F G r S tb c m).Rd (cl E F G r S tb c m).Wr) {st : MachineState}
    (hA : AtT k E F G r S tb c m c.stop st) : Eventually tr (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = m.regs.get64 r) ∧ st'.data.df = false ∧ Moved S (E.slotV c.worker) m st.data.dmem st'.data.dmem ∧
      ∀ ks, (E.K F G r).I c.worker ks m.dmem → (E.K F G r).I c.worker (ks ++ [c]) st'.data.dmem) st := by
  rcases hA with ⟨h1, -⟩ | ⟨-, g, hA⟩
  · exact absurd h1 (Nat.lt_irrefl _)
  obtain ⟨hP, hE⟩ := hA.p
  have hR := h.regs hP.low regs146
  refine At2.walkR hl hp hA (hR.cutIn h.good hA.fixed) w146 ⟨trivial, trivial⟩ ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  obtain ⟨e1, e2, e3, -⟩ := hA.exit hm hpc kX
  have hw : writesWithin w146.S0 dirtyF = true := by
    have := kX; simp only [exitOk, Bool.and_eq_true] at this; exact this.2
  obtain ⟨hK, hS⟩ := leafX h.good hA hR hm hw limF.2.2
  refine .done _ ⟨e1, e2, e3.1, (hK hP.keep).1, movedJ h (fun q hq ↦ .inl hq) (hS.mono fun q hq ↦ .inr (hq.elim id fun ⟨p, hp, h0, _⟩ ↦ ?_)) e3.2, fun ks hI ↦ ?_⟩
  · rw [List.mem_singleton.mp hp] at h0
    exact absurd h0 (by decide)
  have hv : GOk [] [] (c146.envAt k g st.data) g := fun _ _ ↦ rfl
  have hb0 : (c146.envAt k g st.data).base 8 = E.slot c.worker := hP.low 26 (by decide)
  have h1 : ∀ i < 8, st1.data.dmem.get? (E.slot c.worker + BitVec.ofNat 64 i) = some (Sym.byteOf (g 73) i) := fun i hi ↦ by
    obtain ⟨r', b, nA, -, -, -, hb, hby⟩ := wordOk_bytes (B := c146.toCut) (d' := st.data) (ret' := (Host.addrOf (k + c146.ret)).toBitVec) hv hm slotX.2
    have := hby i hi
    rw [← show E.slot c.worker = b from hb0.symm.trans hb, Nat.zero_add] at this
    exact this
  have h2 : ∀ i < 96, st1.data.dmem.get? (E.slot c.worker + 8#64 + BitVec.ofNat 64 i) = some (sumsByte (sumsAt E F G r c m c.stop) i) := fun i hi ↦ by
    obtain ⟨r', b, nA, -, -, -, hb, hby⟩ := wordOk_bytes (B := c146.toCut) (d' := st.data) (ret' := (Host.addrOf (k + c146.ret)).toBitVec) hv hm
      (List.all_eq_true.mp slotX.1 (i / 8) (List.mem_range.mpr (by omega)))
    have := hby (i % 8) (by show i % 8 < 8; omega)
    rw [← show E.slot c.worker = b from hb0.symm.trans hb, show 8 + 8 * (i / 8) + i % 8 = 8 + i by omega, BitVec.ofNat_add, ← BitVec.add_assoc] at this
    rw [sumsByte_eq _ hi, ← hE.acc (i / 8) (by omega)]
    exact this
  have hw1 : WordAt st1.data.dmem (E.slot c.worker) 8 1 := wordAt_of_digits (by decide) fun i hi ↦ by
    rw [h1 i hi, hE.g73]
    unfold Sym.byteOf
    rw [Nat.pow_mul]
    rfl
  obtain ⟨hf, hs⟩ := RoundMsg.slotVal_of hw1 h2
  exact ⟨⟨fun _ ↦ by simp, fun _ ↦ hf⟩, fun _ ↦ hw1.2, hs.trans (sumsAt_stop hI.2.2)⟩

end ProverX64V3Clmul.Whir.FoldMsg.Job
