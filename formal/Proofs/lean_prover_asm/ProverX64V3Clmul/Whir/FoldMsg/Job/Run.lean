module

public import ProverX64V3Clmul.Whir.FoldMsg.Job.Steps
public import ProverX64V3Clmul.Whir.FoldMsg.Task.Run
public import ProverAsm.Runtime.X64.ClaimConf
import all ProverX64V3Clmul.Whir.FoldMsg.Job.State
import all ProverX64V3Clmul.Whir.FoldMsg.Job.Steps
import all ProverX64V3Clmul.Whir.FoldMsg.Job.Checks
import all ProverX64V3Clmul.Whir.FoldMsg.Job.Walks

/-!
# `fold_and_msg_lsb`'s job meets its contract (x86-64)

- `sCall`: from a claim's entry to the call of `__tls_get_addr`; `atBack`: the machine at its return is at the cut `c14`; `s14`: to the first task;
- `fold_run`: **the contract `ClaimRunSlots` of the job**. No claim stops: the code's panics need chunks of length zero, or a worker without a slot.
-/

namespace ProverX64V3Clmul.Whir.FoldMsg.Job

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE LeanVM.Parameters
open ProverX64V3Clmul.Whir.AdjacentDots ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.Whir.RoundMsg (tasksN total full slotVal)
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift)
open ProverX64V3Clmul.KeccakGkr.RowsSums (Sums accW noH num_eq nv_lit nv_lt nv_not edgeC)
open ProverAsm.Statement.Commit.X64 (InRegions)

set_option Elab.async false

/-- The pushed registers' words. -/
def savedR : List Write := savedW.tail

/-- **At the call**, what the code knows: the callee-saved registers, and the pushed ones in the frame. -/
structure AtC [Host] (k : Nat) (E : FoldEnv) (m : MachineData) (st : MachineState) : Prop where
  ret : retOf st.data = Host.addrOf (k + 14)
  rbx : st.data.regs.get64 .rbx = reg m .rdx
  r12 : st.data.regs.get64 .r12 = E.view
  r14 : st.data.regs.get64 .r14 = E.data
  r15 : st.data.regs.get64 .r15 = reg m .rsi
  words : ∀ w ∈ savedR, ∀ i < 8, ∃ j < 16, w.v = .var j ∧ st.data.dmem.get? (rspOf st.data + BitVec.ofNat 64 (w.off + i)) = some (Sym.byteOf (fixedG m 256 j) i)

variable [Host] {E : FoldEnv} {F G : ℕ → F192} {r : F192} {S Sm : Nat} {B : BitVec 64 → Prop} {e : DataMem} {tb : BitVec 64} {c : Claim} {m : MachineData}
  {k kt kb ka : Nat} {tr : MachineState → (MachineState → Prop) → Prop}

/-- The bases of the objects. -/
theorem bases (h : Hyp E F G r S Sm B e tb c m) {env : Env} (hr : env.regions = rsJ.map fun p ↦ (gJ E tb c m p.1, p.2)) :
    ∀ r, 1 ≤ r → r < 9 → env.base r = [0, E.data, E.view, E.clo, E.pair, E.ec, E.cks, tb + addrOf workerIdDtpoffLabel, E.slot c.worker].getD r 0 := fun r h1 h8 ↦ by
  have hb : ∀ {r : Nat} {a : BitVec 64} {n : Nat}, env.regions[r]? = some (a, n) → env.base r = a := fun h ↦ Env.base_eq h
  interval_cases r
  · exact (hb (n := 16) (by rw [hr]; rfl)).trans (gJ_5 h)
  · exact hb (n := 24) (by rw [hr]; rfl)
  · exact hb (n := 24) (by rw [hr]; rfl)
  · exact hb (n := 16) (by rw [hr]; rfl)
  · exact hb (n := 8) (by rw [hr]; rfl)
  · exact hb (n := 48) (by rw [hr]; rfl)
  · exact hb (n := 8) (by rw [hr]; rfl)
  · exact hb (n := 104) (by rw [hr]; rfl)

/-- **The claim's entry** is at the cut `entry`. -/
theorem atEntry (h : Hyp E F G r S Sm B e tb c m) : At2 k m 256 (cl E F G r S tb c m).Out noH entry (fun _ _ ↦ True) (gJ E tb c m) ⟨m, Host.addrOf k⟩ := by
  have hf : Fixed m 256 (gJ E tb c m) := gJ_fixed
  refine atCut (x := cl E F G r S tb c m) h.good hf (h.regs (fun _ _ ↦ rfl) regsE) rfl rfl (Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ by cases hp)
    (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp)) trivial
  · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hp
    have hr := (hf.regs r).symm
    cases r
    case rsp =>
      show rspOf m = gJ E tb c m 17 + BitVec.ofInt 64 ((256 : Nat) : Int)
      rw [BitVec.ofInt_natCast]
      exact hf.base.symm
    case rdi => exact hr.trans (BitVec.add_zero _).symm
    all_goals exact hr
  · rcases List.mem_cons.mp hw with rfl | hw
    · show m.dmem.get? (gJ E tb c m 17 + BitVec.ofNat 64 (256 + i)) = some (Sym.byteOf (gJ E tb c m 16) i)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, hf.base, hf.ret]
      refine get?_of_word (fun j hj ↦ ?_) hi
      have := h.ent.stack.2.2 (S + j) (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this
    · exact chain_words h (env := entry.envAt k (gJ E tb c m) m) (fun _ _ ↦ rfl) (bases h rfl) w hw i hi

/-- **To the call.** -/
theorem sCall (hp : Placed WhirAccumulateMsgChunksClosure1.code k) (h : Hyp E F G r S Sm B e tb c m) (hl : Lift tr (cl E F G r S tb c m).Rd (cl E F G r S tb c m).Wr) :
    Eventually tr (fun st ↦ AtCall S 256 m st ∧ AtC k E m st) ⟨m, Host.addrOf k⟩ := by
  have hA := atEntry (k := k) h
  have hR := h.regs (C := entry) (g := gJ E tb c m) (fun _ _ ↦ rfl) regsE
  refine At2.walkR hl hp hA (hR.cutIn h.good hA.fixed) wE ⟨rfl, trivial⟩ ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  have hw : writesWithin wE.S0 dirtyF = true := by decide +kernel
  obtain ⟨-, hS⟩ := leafX (lf := dirtyF) h.good hA hR hm hw (show limC 256 entry dirtyF dirtyF = true by decide +kernel)
  have rg : ∀ {r : Reg64} {v : Sym}, wE.S0.reg r = some v → st1.data.regs.get64 r = v.eval (entry.envAt k (gJ E tb c m) m) := fun hr ↦ hm.regs _ _ hr
  have hrsp : rspOf st1.data = gJ E tb c m 17 := (rg (r := .rsp) (v := .ptr 0 0) (by decide +kernel)).trans (BitVec.add_zero _)
  refine .done _ ⟨⟨hpc.1, hrsp, rg (r := .rdi) (v := .label workerIdTlsIndexLabel) (by decide +kernel), ⟨hS.mono fun a ha ↦ .inr (ha.elim id fun ⟨q, hq, h0, _⟩ ↦ ?_),
    hm.kept_ro hA.wf⟩, hm.df.trans h.ent.df⟩, hpc.2, rg (r := .rbx) (v := .var 3) (by decide +kernel), (rg (r := .r12) (v := .ptr 2 0) (by decide +kernel)).trans (BitVec.add_zero _),
    ((rg (r := .r14) (v := .ptr 1 0) (by decide +kernel)).trans (BitVec.add_zero _)).trans (gJ_5 h), rg (r := .r15) (v := .var 4) (by decide +kernel), fun w hw i hi ↦ ?_⟩
  · rw [show dirtyF = [(0, 0, 256)] from rfl, List.mem_singleton] at hq
    subst hq
    exact absurd h0 (by decide)
  · have hv : GOk [] [] (entry.envAt k (gJ E tb c m) m) (gJ E tb c m) := fun _ _ ↦ rfl
    have ok : savedR.all (fun w ↦ wordOk [] [] entry.toCut entry.toCut wE.S0 w && decide (w.r = 0) && decide (w.n = 8) &&
        (match w.v with | .var j => decide (j < 16) | _ => false)) = true := by decide +kernel
    have hw' := List.all_eq_true.mp ok w hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hw'
    obtain ⟨⟨⟨w1, w2⟩, w3⟩, w4⟩ := hw'
    obtain ⟨r', b, nA, -, -, -, hb, hby⟩ := wordOk_bytes (B := entry.toCut) (d' := m) (ret' := (Host.addrOf (k + entry.ret)).toBitVec) hv hm w1
    have hb0 : gJ E tb c m 17 = b := by rw [← hb, w2]; rfl
    split at w4
    · rename_i j hj
      refine ⟨j, of_decide_eq_true w4, hj, ?_⟩
      rw [hrsp, hb0]
      have := hby i (by omega)
      rw [hj, show (Sym.var j).eval (entry.toCut.env (gJ E tb c m) m (Host.addrOf (k + entry.ret)).toBitVec) = fixedG m 256 j from
        ite_eq_left (by have := of_decide_eq_true w4; omega)] at this
      exact this
    · cases w4

/-- **Back from the call**, at `c14`: `m` has the memory after it. -/
theorem atBack {d : DataMem} {st1 st : MachineState} (h : Hyp E F G r S Sm B e tb c { m with dmem := d }) (hat : AtCall S 256 m st1) (hC : AtC k E m st1) (hb : Back 256 tb st1 d st) :
    At2 k { m with dmem := d } 256 (cl E F G r S tb c { m with dmem := d }).Out noH c14 (fun g _ ↦ g = gJ E tb c { m with dmem := d }) (gJ E tb c { m with dmem := d }) st := by
  have hf : Fixed { m with dmem := d } 256 (gJ E tb c { m with dmem := d }) := gJ_fixed
  have hsp : gJ E tb c { m with dmem := d } 17 = rspOf st1.data := hat.rsp.symm
  have sv : ∀ {r : Reg64} {v : BitVec 64}, calleeSaved r = true → st1.data.regs.get64 r = v → st.data.regs.get64 r = v := fun hc hr ↦ (hb.regs _ hc).trans hr
  refine atCut (x := cl E F G r S tb c { m with dmem := d }) h.good hf (h.regs (fun _ _ ↦ rfl) regs14) hb.mem (hb.pc.trans hC.ret) (Cut2.match_of (fun p hp ↦ ?_)
    (fun w hw i hi ↦ ?_) (fun p hp ↦ by cases hp) (fun p hp ↦ ?_) (fun p hp ↦ by cases hp) (bd_ok h rfl fun _ _ ↦ rfl)) rfl
  · have hp' : p ∈ [(.rsp, .ptr 0 8), (.rax, .var 36), (.rbx, .var 3), (.r12, .ptr 2 0), (.r14, .ptr 1 0), (.r15, (Sym.var 4))] := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl
    · show rspOf st.data = gJ E tb c { m with dmem := d } 17 + 8#64
      rw [hsp]; exact hb.rsp
    · exact hb.rax
    · exact (sv rfl hC.rbx).trans (hf.regs .rdx).symm
    · exact (sv rfl hC.r12).trans (BitVec.add_zero _).symm
    · exact ((sv rfl hC.r14).trans (gJ_5 h).symm).trans (BitVec.add_zero _).symm
    · exact (sv rfl hC.r15).trans (hf.regs .rsi).symm
  · rw [hb.mem]
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_cons.mp hw with rfl | hw
      · show d.get? (gJ E tb c { m with dmem := d } 17 + BitVec.ofNat 64 (256 + i)) = some (Sym.byteOf (gJ E tb c { m with dmem := d } 16) i)
        rw [BitVec.ofNat_add, ← BitVec.add_assoc, hf.base, hf.ret]
        refine get?_of_word (fun j hj ↦ ?_) hi
        have := h.ent.stack.2.2 (S + j) (by omega)
        rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this
      · have hw8 : w.r = 0 ∧ w.n = 8 ∧ w.off + 8 ≤ 264 := by
          have : ∀ w ∈ savedR, w.r = 0 ∧ w.n = 8 ∧ w.off + 8 ≤ 264 := by decide
          exact this w hw
        obtain ⟨j, hj, hv, hg⟩ := hC.words w hw i (hw8.2.1 ▸ hi)
        have hi8 : i < 8 := hw8.2.1 ▸ hi
        rw [hw8.1, hv]
        show d.get? (gJ E tb c { m with dmem := d } 17 + _) = some (Sym.byteOf (gJ E tb c { m with dmem := d } j) i)
        rw [hsp, hb.frame _ (by omega), hg]
        refine congrArg (fun v ↦ some (Sym.byteOf v i)) ?_
        rw [show gJ E tb c { m with dmem := d } j = fixedG { m with dmem := d } 256 j from ite_eq_left (by omega)]
        unfold fixedG
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · exact chain_words h (env := c14.envAt k (gJ E tb c { m with dmem := d }) st.data) (fun _ _ ↦ rfl) (bases h rfl) w hw i hi
  · rcases List.mem_cons.mp hp with rfl | hp
    · refine (ProverAsm.Bus.X64.Sort.ev_add _ _).trans ?_
      exact (BitVec.add_zero _).symm
    · exact slot_al rfl (fun _ _ ↦ rfl) p hp

/-- The slot's first word, its low `32` bits. -/
theorem tag_ev {env : Env} {w : Nat} (h : env.vars 72 = BitVec.ofNat 64 w) :
    (SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 72)) (.lit 1)).eval env = decide (w % 2 ^ 32 = 1) := by
  show CmpOp.apply .eq .W32 (UnOp.apply (.bytes 0 4) .W64 (env.vars 72)) (BitVec.ofNat 64 1) = _
  rw [h]
  simp only [CmpOp.apply, UnOp.apply, Sym.bytesOf]
  refine (beq_eq_decide _ _).trans (decide_eq_decide.mpr ?_)
  rw [← BitVec.toNat_inj]
  simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

omit [Host] in
theorem acc_zero {g : Nat → BitVec 64} (h : ∀ i < 12, g (60 + i) = BitVec.ofNat 64 0) : Acc g 60 szero := fun i hi ↦ (h i hi).trans (by interval_cases i <;> rfl)

/-- **To the first task.** -/
theorem s14 (hp : Placed WhirAccumulateMsgChunksClosure1.code k) (h : Hyp E F G r S Sm B e tb c m) (hl : Lift tr (cl E F G r S tb c m).Rd (cl E F G r S tb c m).Wr) {st : MachineState}
    (hd : st.data.dmem = m.dmem) (hdf : st.data.df = false)
    (hA : At2 k m 256 (cl E F G r S tb c m).Out noH c14 (fun g _ ↦ g = gJ E tb c m) (gJ E tb c m) st) :
    Eventually tr (fun st' ↦ AtT k E F G r S tb c m c.start st' ∧ Moved S (E.slotV c.worker) m m.dmem st'.data.dmem) st := by
  have hR := h.regs (C := c14) (g := gJ E tb c m) (fun _ _ ↦ rfl) regs14
  have hP : Pb E F G r S tb c m (gJ E tb c m) st.data := ⟨⟨hdf, by rw [hd]; exact .refl _ _⟩, fun _ _ ↦ rfl⟩
  have hT : E.T < 2 ^ 64 := by have := h.inp.slotsEnd; unfold NoWrap at this; omega
  have r1 := room_ev (env := c14.envAt k (gJ E tb c m) st.data) (T := E.T) (w := c.worker) rfl rfl h.ent.claim.2.2 hT
  have v4 : (Sym.var 4).eval (c14.envAt k (gJ E tb c m) st.data) = BitVec.ofNat 64 c.start := gJ_4 h
  have v3 : (Sym.var 3).eval (c14.envAt k (gJ E tb c m) st.data) = BitVec.ofNat 64 c.stop := gJ_3 h
  have hs64 : c.stop < 2 ^ 64 := h.ent.rdx ▸ (reg m .rdx).isLt
  have hcs := h.nums.2.1
  have r2 := nv_not (nv_lt v4 v3 (by omega) hs64)
  have r3 := tag_ev (env := c14.envAt k (gJ E tb c m) st.data) h.tag
  obtain ⟨ks, hI⟩ := h.ent.slot
  have none146 : ¬ (SBool.not (.cmp .ult .W64 (.var 4) (.var 3))).eval (c14.envAt k (gJ E tb c m) st.data) = true := fun e ↦ absurd hcs (of_decide_eq_true (r2.symm.trans e))
  have done : ∀ {st1 : MachineState}, AtT k E F G r S tb c m c.start st1 → SameOutside st.data.dmem st1.data.dmem (fun q ↦ E.slotV c.worker q ∨ scratch m S q) →
      AtT k E F G r S tb c m c.start st1 ∧ Moved S (E.slotV c.worker) m m.dmem st1.data.dmem := fun hat hs ↦
    ⟨hat, movedJ h (fun q hq ↦ .inl hq) (by rw [← hd]; exact hs) hat.keep.2⟩
  refine At2.walkR hl hp hA (hR.cutIn h.good hA.fixed) w14 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · rintro st1 ⟨-, hc, -⟩; exact absurd (r1.symm.trans hc.1) (by decide)
  · rintro st1 ⟨-, hc, -⟩; exact absurd hc.1 none146
  · rintro st1 ⟨hm, hc, hpc⟩
    have hz : wordOf m.dmem (E.slot c.worker) 8 % 2 ^ 32 = 1 := of_decide_eq_true (r3.symm.trans hc.2.1)
    have hf : full m.dmem (E.slot c.worker) := by unfold full; omega
    have hw := hI.2.1 (hI.1.1 hf)
    have hv := vF
    simp only [Bool.and_eq_true] at hv
    obtain ⟨n1, n2, n3⟩ := nextJ (B' := c77) h hA hP hm hpc kF limS.1 hv.1.1 only8.2 regs14 regs77 rfl rfl
    refine .done _ (done (.inl ⟨hcs, _, n3 _ ⟨n1, (valsC_get hv.1.2 (s := .var 4) (by simp)).trans v4, (valsC_get hv.1.2 (s := .var 72) (by simp)).trans (h.tag.trans (congrArg _ hw)), ?_⟩⟩) n2)
    rw [sumsAt_start]
    exact fun i hi ↦ (accC_get hv.2 hi).trans (h.sums hf i hi)
  · rintro st1 ⟨-, hc, -⟩; exact absurd hc.1 none146
  · rintro st1 ⟨hm, hc, hpc⟩
    have hz : ¬ wordOf m.dmem (E.slot c.worker) 8 % 2 ^ 32 = 1 := of_decide_eq_false (r3.symm.trans hc.2.1)
    have hf : ¬ full m.dmem (E.slot c.worker) := fun hf ↦ hz (by rw [hI.2.1 (hI.1.1 hf)]; decide)
    have hv := vE
    simp only [Bool.and_eq_true] at hv
    obtain ⟨n1, n2, n3⟩ := nextJ (B' := c77) h hA hP hm hpc kE limS.1 hv.1.1 only8.2 regs14 regs77 rfl rfl
    refine .done _ (done (.inl ⟨hcs, _, n3 _ ⟨n1, (valsC_get hv.1.2 (s := .var 4) (by simp)).trans v4, valsC_get hv.1.2 (s := .lit 1) (by simp), ?_⟩⟩) n2)
    rw [sumsAt_start, RoundMsg.slotVal_empty hf]
    exact acc_zero fun i hi ↦ accC_get hv.2 hi

public section

/-- **`fold_and_msg_lsb`'s job meets its contract**: on `S` bytes of stack, every claim returns, writes its worker's slot and its tasks' chunks of the two buffers only, leaves the folds there, and
adds its tasks' sums to the slot. Below the claim's frame of `256` bytes are the chunks' closure's `13672`, and, when it streams, its frame of `12736` and the runtime's budget for `memcpy`. It
does not stop: `Stp` is any set. -/
theorem fold_run {rt : Runtime} {tbs : Nat → BitVec 64} {job : Job} {cell : BitVec 64} {Stp : MachineState → Prop} (hp : Placed WhirAccumulateMsgChunksClosure1.code k)
    (hkt : Placed FoldAndMsgLsbClosure0.code kt) (hkb : Placed Closure0Closure02.code kb) (hka : Placed WhirAdjacentDots.code ka) (hd : job.data = E.data) (hen : job.entry = Host.addrOf k)
    (hn : job.tasks = tasksN E.half) (hS : rt.budget + 256 ≤ S) (hS' : taskStack + 256 ≤ S) (hSm : E.stream = true → rt.budget + 12736 + 256 ≤ S) (hi : FoldIn E F G r e)
    (hpl : FoldPlaces E B) :
    ClaimRunSlots rt S E.T tbs True job cell B (E.K F G r) (fun _ ↦ (E.tasksOf F G r).R) (E.tasksOf F G r).W (E.tasksOf F G r).Q (fun _ ↦ 1) Stp e := by
  have hok : (E.tasksOf F G r).Ok E.T job.tasks B e := hn ▸ ok hi hpl
  have sub : ∀ (c : Claim) (m m' : MachineData), rspOf m' = rspOf m → (∀ q, (cl E F G r S (tbs c.worker) c m').Rd q → Rd (E.tasksOf F G r) S (tbs c.worker) c m q) ∧
      ∀ q, (cl E F G r S (tbs c.worker) c m').Wr q → Wr (E.tasksOf F G r) S c m q := fun c m m' hr ↦
    ⟨fun q hq ↦ by have := (ofClaim_rd q).1 hq; unfold Rd scratchRet at *; rw [hr] at this; exact this, fun q hq ↦ by
      have hq : Wr (E.tasksOf F G r) S c m' q := hq
      unfold Wr scratchRet at *; rw [hr] at hq; exact hq⟩
  have hl : ∀ (c : Claim) (m m' : MachineData), rspOf m' = rspOf m → Lift (RunStepIn Host.exe rt.loose (Rd (E.tasksOf F G r) S (tbs c.worker) c m) (Wr (E.tasksOf F G r) S c m))
      (cl E F G r S (tbs c.worker) c m').Rd (cl E F G r S (tbs c.worker) c m').Wr := fun c m m' hr s P hs ↦ .single (.inl (step1Acc_iff.mp (hs.mono (sub c m m' hr).1 (sub c m m' hr).2)))
  refine SlotTasks.run_of_turns hok (f := 256) (by decide) hS (fun _ m st ↦ AtC k E m st) (fun c m h ↦ ?_) fun c m d st1 st h hat hC h' hb ↦ ?_
  · rw [hd, hn] at h
    rw [hen]
    exact sCall (Sm := rt.budget) hp ⟨h, hi, hpl, hS', hSm⟩ (hl c m m rfl)
  · rw [hd, hn] at h'
    have H : Hyp E F G r S rt.budget B e (tbs c.worker) c { m with dmem := d } := ⟨h', hi, hpl, hS', hSm⟩
    have hl' := hl c m { m with dmem := d } rfl
    obtain ⟨s1, s2⟩ := sub c m { m with dmem := d } rfl
    refine ⟨{ At := AtT k E F G r S (tbs c.worker) c { m with dmem := d }
              turn := fun t st h1 h2 hA _ ↦ turn (C := X64.Conf.claim rt (Rd (E.tasksOf F G r) S (tbs c.worker) c m) (Wr (E.tasksOf F G r) S c m)) hp (Task.taskRun hkb hka) hkt H s1 s2
                (fun _ ↦ X64.memcpyR_claim (Nat.le_refl _)) ⟨h1, h2⟩ hA
              leave := fun st hA _ ↦ leave hp H hl' hA }, ?_⟩
    exact s14 hp H hl' hb.mem hb.df (atBack H hat hC hb)

#guard_axioms fold_run

end

end ProverX64V3Clmul.Whir.FoldMsg.Job
