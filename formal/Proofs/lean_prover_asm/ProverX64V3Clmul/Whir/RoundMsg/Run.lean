module

public import ProverX64V3Clmul.Whir.RoundMsg.Steps
public import ProverX64V3Clmul.Whir.AdjacentDots.Run
import all ProverX64V3Clmul.Whir.RoundMsg.State
import all ProverX64V3Clmul.Whir.RoundMsg.Steps
import all ProverX64V3Clmul.Whir.RoundMsg.Edges
import all ProverX64V3Clmul.Whir.RoundMsg.Walks

/-!
# `round_msg_lsb`'s job meets its contract (x86-64)

- `sCall`: from a claim's entry to the call of `__tls_get_addr`; `atBack`: the machine at its return is at the cut `c14`; `s14`: to the first task;
- `msg_run`: **the contract `ClaimRunSlots` of the job**. No claim stops: the code's three panics need a slice shorter than `f`, or a worker without a slot.
-/

namespace ProverX64V3Clmul.Whir.RoundMsg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open ProverX64V3Clmul.Whir.AdjacentDots ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift)
open ProverX64V3Clmul.KeccakGkr.RowsSums (Sums accW noH num_eq nv_lit nv_add nv_shl nv_lt nv_eq8 nv_and nv_not pv_add pv_zero edgeC)
open ProverAsm.Statement.Commit.X64 (InRegions)

set_option Elab.async false

/-- The pushed registers' words. -/
def savedR : List Write := savedW.tail

/-- **At the call**, what the code knows: the callee-saved registers, and the pushed ones in the frame. -/
structure AtC [Host] (k : Nat) (E : MsgEnv) (m : MachineData) (st : MachineState) : Prop where
  ret : retOf st.data = Host.addrOf (k + 14)
  rbx : st.data.regs.get64 .rbx = E.view
  r13 : st.data.regs.get64 .r13 = reg m .rdx
  r14 : st.data.regs.get64 .r14 = E.data
  r15 : st.data.regs.get64 .r15 = reg m .rsi
  words : ∀ w ∈ savedR, ∀ i < 8, ∃ j < 16, w.v = .var j ∧ st.data.dmem.get? (rspOf st.data + BitVec.ofNat 64 (w.off + i)) = some (Sym.byteOf (fixedG m 400 j) i)

variable [Host] {E : MsgEnv} {F G : ℕ → F192} {S : Nat} {B : BitVec 64 → Prop} {e : DataMem} {tb : BitVec 64} {c : Claim} {m : MachineData}
  {k ka : Nat} {tr : MachineState → (MachineState → Prop) → Prop}

/-- The bases of the objects. -/
theorem bases (h : Hyp E F G S B e tb c m) {env : Env} (hr : env.regions = rsJ.map fun p ↦ (gJ E tb c m p.1, p.2)) :
    ∀ r, 1 ≤ r → r < 8 → env.base r = [0, E.data, E.view, E.run, E.clo, E.nAt, tb + addrOf workerIdDtpoffLabel, E.slot c.worker].getD r 0 := fun r h1 h8 ↦ by
  have hb : ∀ {r : Nat} {a : BitVec 64} {n : Nat}, env.regions[r]? = some (a, n) → env.base r = a := fun h ↦ Env.base_eq h
  interval_cases r
  · exact (hb (n := 16) (by rw [hr]; rfl)).trans (gJ_5 h)
  · exact hb (n := 24) (by rw [hr]; rfl)
  · exact hb (n := 8) (by rw [hr]; rfl)
  · exact hb (n := 40) (by rw [hr]; rfl)
  · exact hb (n := 8) (by rw [hr]; rfl)
  · exact hb (n := 8) (by rw [hr]; rfl)
  · exact hb (n := 104) (by rw [hr]; rfl)

/-- **The claim's entry** is at the cut `entry`. -/
theorem atEntry (h : Hyp E F G S B e tb c m) : At2 k m 400 (cl E F G S tb c m).Out noH entry (fun _ _ ↦ True) (gJ E tb c m) ⟨m, Host.addrOf k⟩ := by
  have hf : Fixed m 400 (gJ E tb c m) := gJ_fixed
  refine atCut (x := cl E F G S tb c m) h.good hf (h.regs (fun _ _ ↦ rfl) (by decide +kernel)) rfl rfl (Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ by cases hp)
    (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp)) trivial
  · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hp
    have hr := (hf.regs r).symm
    cases r
    case rsp =>
      show rspOf m = gJ E tb c m 17 + BitVec.ofInt 64 ((400 : Nat) : Int)
      rw [BitVec.ofInt_natCast]
      exact hf.base.symm
    case rdi => exact hr.trans (BitVec.add_zero _).symm
    all_goals exact hr
  · rcases List.mem_cons.mp hw with rfl | hw
    · show m.dmem.get? (gJ E tb c m 17 + BitVec.ofNat 64 (400 + i)) = some (Sym.byteOf (gJ E tb c m 16) i)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, hf.base, hf.ret]
      refine get?_of_word (fun j hj ↦ ?_) hi
      have := h.ent.stack.2.2 (S + j) (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this
    · exact chain_words h (env := entry.envAt k (gJ E tb c m) m) (fun _ _ ↦ rfl) (bases h rfl) w hw i hi

/-- **To the call.** -/
theorem sCall (hp : Placed RoundMsgLsbClosure2Closure1.code k) (h : Hyp E F G S B e tb c m) (hl : Lift tr (cl E F G S tb c m).Rd (cl E F G S tb c m).Wr) :
    Eventually tr (fun st ↦ AtCall S 400 m st ∧ AtC k E m st) ⟨m, Host.addrOf k⟩ := by
  have hA := atEntry (k := k) h
  have hR := h.regs (C := entry) (g := gJ E tb c m) (fun _ _ ↦ rfl) (by decide +kernel)
  refine At2.walkR hl hp hA (hR.cutIn h.good hA.fixed) wE ⟨rfl, trivial⟩ ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  have hw : writesWithin wE.S0 dirtyF = true := by decide +kernel
  obtain ⟨-, hS⟩ := leafX (lf := dirtyF) h.good hA hR hm hw (show limC 400 entry dirtyF dirtyF = true by decide +kernel)
  have rg : ∀ {r : Reg64} {v : Sym}, wE.S0.reg r = some v → st1.data.regs.get64 r = v.eval (entry.envAt k (gJ E tb c m) m) := fun hr ↦ hm.regs _ _ hr
  have hrsp : rspOf st1.data = gJ E tb c m 17 := (rg (r := .rsp) (v := .ptr 0 0) (by decide +kernel)).trans (BitVec.add_zero _)
  refine .done _ ⟨⟨hpc.1, hrsp, rg (r := .rdi) (v := .label workerIdTlsIndexLabel) (by decide +kernel), ⟨hS.mono fun a ha ↦ .inr (ha.elim id fun ⟨q, hq, h0, _⟩ ↦ ?_),
    hm.kept_ro hA.wf⟩, hm.df.trans h.ent.df⟩, hpc.2, (rg (r := .rbx) (v := .ptr 2 0) (by decide +kernel)).trans (BitVec.add_zero _), rg (r := .r13) (v := .var 3) (by decide +kernel),
    ((rg (r := .r14) (v := .ptr 1 0) (by decide +kernel)).trans (BitVec.add_zero _)).trans (gJ_5 h), rg (r := .r15) (v := .var 4) (by decide +kernel), fun w hw i hi ↦ ?_⟩
  · rw [show dirtyF = [(0, 0, 400)] from rfl, List.mem_singleton] at hq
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
      rw [hj, show (Sym.var j).eval (entry.toCut.env (gJ E tb c m) m (Host.addrOf (k + entry.ret)).toBitVec) = fixedG m 400 j from
        ite_eq_left (by have := of_decide_eq_true w4; omega)] at this
      exact this
    · cases w4

/-- **Back from the call**, at `c14`: `m` has the memory after it. -/
theorem atBack {d : DataMem} {st1 st : MachineState} (h : Hyp E F G S B e tb c { m with dmem := d }) (hat : AtCall S 400 m st1) (hC : AtC k E m st1) (hb : Back 400 tb st1 d st) :
    At2 k { m with dmem := d } 400 (cl E F G S tb c { m with dmem := d }).Out noH c14 (fun g _ ↦ g = gJ E tb c { m with dmem := d }) (gJ E tb c { m with dmem := d }) st := by
  have hf : Fixed { m with dmem := d } 400 (gJ E tb c { m with dmem := d }) := gJ_fixed
  have hsp : gJ E tb c { m with dmem := d } 17 = rspOf st1.data := hat.rsp.symm
  have sv : ∀ {r : Reg64} {v : BitVec 64}, calleeSaved r = true → st1.data.regs.get64 r = v → st.data.regs.get64 r = v := fun hc hr ↦ (hb.regs _ hc).trans hr
  refine atCut (x := cl E F G S tb c { m with dmem := d }) h.good hf (h.regs (fun _ _ ↦ rfl) (by decide +kernel)) hb.mem (hb.pc.trans hC.ret) (Cut2.match_of (fun p hp ↦ ?_)
    (fun w hw i hi ↦ ?_) (fun p hp ↦ by cases hp) (fun p hp ↦ ?_) (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp)) rfl
  · have hp' : p ∈ [(.rsp, .ptr 0 8), (.rax, .var 36), (.rbx, .ptr 2 0), (.r13, .var 3), (.r14, .ptr 1 0), (.r15, (Sym.var 4))] := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl
    · show rspOf st.data = gJ E tb c { m with dmem := d } 17 + 8#64
      rw [hsp]; exact hb.rsp
    · exact hb.rax
    · exact (sv rfl hC.rbx).trans (BitVec.add_zero _).symm
    · exact (sv rfl hC.r13).trans (hf.regs .rdx).symm
    · exact ((sv rfl hC.r14).trans (gJ_5 h).symm).trans (BitVec.add_zero _).symm
    · exact (sv rfl hC.r15).trans (hf.regs .rsi).symm
  · rw [hb.mem]
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_cons.mp hw with rfl | hw
      · show d.get? (gJ E tb c { m with dmem := d } 17 + BitVec.ofNat 64 (400 + i)) = some (Sym.byteOf (gJ E tb c { m with dmem := d } 16) i)
        rw [BitVec.ofNat_add, ← BitVec.add_assoc, hf.base, hf.ret]
        refine get?_of_word (fun j hj ↦ ?_) hi
        have := h.ent.stack.2.2 (S + j) (by omega)
        rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this
      · have hw8 : w.r = 0 ∧ w.n = 8 ∧ w.off + 8 ≤ 408 := by
          have : ∀ w ∈ savedR, w.r = 0 ∧ w.n = 8 ∧ w.off + 8 ≤ 408 := by decide
          exact this w hw
        obtain ⟨j, hj, hv, hg⟩ := hC.words w hw i (hw8.2.1 ▸ hi)
        have hi8 : i < 8 := hw8.2.1 ▸ hi
        rw [hw8.1, hv]
        show d.get? (gJ E tb c { m with dmem := d } 17 + _) = some (Sym.byteOf (gJ E tb c { m with dmem := d } j) i)
        rw [hsp, hb.frame _ (by omega), hg]
        refine congrArg (fun v ↦ some (Sym.byteOf v i)) ?_
        rw [show gJ E tb c { m with dmem := d } j = fixedG { m with dmem := d } 400 j from ite_eq_left (by omega)]
        unfold fixedG
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · exact chain_words h (env := c14.envAt k (gJ E tb c { m with dmem := d }) st.data) (fun _ _ ↦ rfl) (bases h rfl) w hw i hi
  · have hp' : p ∈ [(Sym.bin .add .W64 (.var 36) (.label workerIdDtpoffLabel), 6, (0 : Int)), (slotA, 7, 0)] := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · refine (ProverAsm.Bus.X64.Sort.ev_add _ _).trans ?_
      exact (BitVec.add_zero _).symm
    · have v38 : (Sym.var 38).eval (c14.envAt k (gJ E tb c { m with dmem := d }) st.data) = BitVec.ofNat 64 c.worker := rfl
      have v30 : (Sym.var 30).eval (c14.envAt k (gJ E tb c { m with dmem := d }) st.data) = E.slots := rfl
      refine (pv_add (pv_zero v30) (nv_shl v38 (by decide))).trans ?_
      rw [Nat.zero_add, Nat.mul_comm]
      exact (BitVec.add_zero _).symm

omit [Host] in
theorem v46 : (highC g46 && accC g46 60 fun i ↦ .var (60 + i)) = true := by decide +kernel
omit [Host] in
theorem v80 : highC g80 = true := by decide +kernel

/-- **To the first task.** -/
theorem s14 (hp : Placed RoundMsgLsbClosure2Closure1.code k) (h : Hyp E F G S B e tb c m) (hl : Lift tr (cl E F G S tb c m).Rd (cl E F G S tb c m).Wr) {st : MachineState}
    (hd : st.data.dmem = m.dmem) (hdf : st.data.df = false)
    (hA : At2 k m 400 (cl E F G S tb c m).Out noH c14 (fun g _ ↦ g = gJ E tb c m) (gJ E tb c m) st) : Eventually tr (AtT k E F G S tb c m c.start) st := by
  have hR := h.regs (C := c14) (g := gJ E tb c m) (fun _ _ ↦ rfl) (by decide +kernel)
  have hK : Keep (cl E F G S tb c m) st.data := ⟨hdf, by rw [hd]; exact .refl _ _⟩
  have hP : Pc E F G S tb c m (gJ E tb c m) st.data := ⟨hK, fun _ _ ↦ rfl⟩
  have hT : E.T < 2 ^ 64 := by have := h.msg.slotsEnd; unfold NoWrap at this; omega
  have r1 := room_ev (env := c14.envAt k (gJ E tb c m) st.data) (T := E.T) (w := c.worker) rfl rfl h.ent.claim.2.2 hT
  have v4 : (Sym.var 4).eval (c14.envAt k (gJ E tb c m) st.data) = BitVec.ofNat 64 c.start := gJ_4 h
  have v3 : (Sym.var 3).eval (c14.envAt k (gJ E tb c m) st.data) = BitVec.ofNat 64 c.stop := gJ_3 h
  have hs64 : c.stop < 2 ^ 64 := h.ent.rdx ▸ (reg m .rdx).isLt
  have hcs := h.nums.2.1
  have r2 := nv_not (nv_lt v4 v3 (by omega) hs64)
  have hv : (Sym.var 72).eval (c14.envAt k (gJ E tb c m) st.data) = BitVec.ofNat 64 (wordOf m.dmem (E.slot c.worker) 8) := by
    show gJ E tb c m 72 = _
    rw [← h.tag, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have r3 := nv_eq8 (nv_and (w := .W8) (m := 1) hv (by decide) (by decide)) (nv_lit 0) (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)) (by decide)
  rw [Nat.and_one_is_mod] at r3
  have lim : limC 400 c14 dirtyS dirtyF = true := by decide +kernel
  refine At2.walkR hl hp hA (hR.cutIn h.good hA.fixed) w14 ⟨trivial, trivial, trivial, trivial, trivial⟩ ⟨?_, ?_, ?_, ?_, trivial⟩
  · rintro st1 ⟨-, hc, -⟩; exact absurd (r1.symm.trans hc.1) (by decide)
  · rintro st1 ⟨-, hc, -⟩
    exact absurd hcs (of_decide_eq_true (r2.symm.trans hc.1))
  · rintro st1 ⟨hm, hc, hpc⟩
    have hz : wordOf m.dmem (E.slot c.worker) 8 % 2 = 0 := of_decide_eq_true (r3.symm.trans hc.1)
    exact .done _ (.inl ⟨rfl, .inr (nextM h hA hP hm hpc k80 lim v80 (by decide +kernel) (by decide +kernel) (fun q hq ↦ by cases hq) fun hp ↦ ⟨hp, by
      rw [sumsAt_start]; exact slotVal_empty fun hf ↦ by unfold full at hf; omega⟩)⟩)
  · rintro st1 ⟨hm, hc, hpc⟩
    have hz : ¬ wordOf m.dmem (E.slot c.worker) 8 % 2 = 0 := of_decide_eq_false (r3.symm.trans hc.1)
    have hv := v46
    simp only [Bool.and_eq_true] at hv
    exact .done _ (.inl ⟨rfl, .inl (nextM h hA hP hm hpc k46 lim hv.1 (by decide +kernel) (by decide +kernel) (fun q hq ↦ by cases hq) fun hp ↦ ⟨hp, by
      rw [sumsAt_start]
      exact fun i hi ↦ (accC_get hv.2 hi).trans (h.sums (by unfold full; omega) i hi)⟩)⟩)

public section

/-- **`round_msg_lsb`'s job meets its contract**: on `S` bytes of stack, the runtime's budget below the frame of `400` and `adjacent_dots`' `920`, every claim returns, writes its
worker's slot only, and adds its tasks' sums to it. It does not stop: `Stp` is any set. -/
theorem msg_run {rt : Runtime} {tbs : Nat → BitVec 64} {job : Job} {cell : BitVec 64} {Stp : MachineState → Prop} (hp : Placed RoundMsgLsbClosure2Closure1.code k)
    (hka : Placed WhirAdjacentDots.code ka) (hd : job.data = E.data) (hen : job.entry = Host.addrOf k) (hn : job.tasks = tasksN E.n) (hS : rt.budget + 400 ≤ S) (hS' : 1320 ≤ S)
    (hi : MsgIn E F G e) (hpl : MsgPlaces E B) :
    ClaimRunSlots rt S E.T tbs True job cell B (E.K F G) (fun _ ↦ (E.tasksOf F G).R) (E.tasksOf F G).W (E.tasksOf F G).Q (fun _ ↦ 1) Stp e := by
  have hok : (E.tasksOf F G).Ok E.T job.tasks B e := hn ▸ ok hi hpl
  have hl : ∀ (c : Claim) (m m' : MachineData), rspOf m' = rspOf m → Lift (RunStepIn Host.exe rt.loose (Rd (E.tasksOf F G) S (tbs c.worker) c m) (Wr (E.tasksOf F G) S c m))
      (cl E F G S (tbs c.worker) c m').Rd (cl E F G S (tbs c.worker) c m').Wr := fun c m m' hr s P hs ↦ .single (.inl (step1Acc_iff.mp (hs.mono
    (fun q hq ↦ by have := (ofClaim_rd q).1 hq; unfold Rd scratchRet at *; rw [hr] at this; exact this) fun q hq ↦ by
      have hq : Wr (E.tasksOf F G) S c m' q := hq
      unfold Wr scratchRet at *; rw [hr] at hq; exact hq)))
  refine SlotTasks.run_of_turns hok (f := 400) (by decide) hS (fun _ m st ↦ AtC k E m st) (fun c m h ↦ ?_) fun c m d st1 st h hat hC h' hb ↦ ?_
  · rw [hd, hn] at h
    rw [hen]
    exact sCall hp ⟨h, hi, hpl, hS'⟩ (hl c m m rfl)
  · rw [hd, hn] at h'
    have H : Hyp E F G S B e (tbs c.worker) c { m with dmem := d } := ⟨h', hi, hpl, hS'⟩
    have hl' := hl c m { m with dmem := d } rfl
    refine ⟨{ At := AtT k E F G S (tbs c.worker) c { m with dmem := d }
              turn := fun t st _ ht hA _ ↦ (turn hp dotsRun hka H hl' ht hA).monoR fun _ h ↦ ⟨h.1, ⟨h.2.1.mono fun q hq ↦ hq.imp_left .inl, h.2.2⟩, trivial⟩
              leave := fun st hA _ ↦ leave hp H hl' hA }, ?_⟩
    refine (s14 hp H hl' hb.mem hb.df (atBack H hat hC hb)).monoR fun st' hA ↦ ⟨hA, ?_⟩
    exact moved H (d := { m with dmem := d }) ⟨h'.df, .refl _ _⟩ hA.keep.1 hA.keep.2

#guard_axioms msg_run

end

end ProverX64V3Clmul.Whir.RoundMsg
