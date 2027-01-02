module

public import ProverAsm.Bus.X64.Balance.Decompose.LoopHead
public import ProverAsm.Bus.X64.Balance.Decompose.Leave
public import ProverAsm.Bus.X64.Balance.Decompose.JobMle
public import ProverAsm.Bus.X64.Balance.Decompose.JobSent
public import ProverAsm.Bus.X64.Balance.Decompose.JobSize
public import ProverAsm.Bus.X64.Balance.Decompose.KValue
public import ProverAsm.Bus.X64.Balance.Decompose.KJobsLoop
import ProverAsm.Bus.X64.LayoutTables.Kit
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.Balance.Length
import ProverAsm.Heavy

/-!
# A job's value: from its column to the cut after `send`

`Body.jobSeam`: from a job's column (`cJc s`, 5264) through the calls of `mle_eval_par`, `observe` and `send` to the cut `cJs s` (5284), or to a refused allocation of one of the calls. The pool's threads run in `mle_eval_par`, so the
loop's walks start anew after it: the cut is left for the function's `Body` (`Body.loopBack`), the calls are `Body.mleJob` and `Body.jobSent`, and `Body.atCut` enters the loop again with the present memory as the entry.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Bus ProverAsm.Model.Bus.Balance ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Balance
open ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Contract.Bus.Rows
open ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open ProverAsm.Contract.Whir (CallKept)
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Bus.X64.Balance.Forms (InBlk Blocks Below)
open ProverAsm.Bus.X64.Balance.Decompose hiding sideW Held jobsW
open ProverAsm.Transcript.X64Tier.ObserveSite (limbX)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

public section

/-! ## The model of the loop depends on no transcript -/

section
variable {a : BalanceArgs} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8} {r : List E × E × List E}

theorem blocksRun_sent (s : Nat) (cs : List ColumnClaim) (b : Nat) : blocksRun (sentArgs a pv sp bytes) r s cs b = blocksRun a r s cs b := rfl

theorem sideJobs_sent (s : Nat) (cs : List ColumnClaim) : sideJobs (sentArgs a pv sp bytes) r s cs = sideJobs a r s cs := rfl

theorem sidesVal_sent : ∀ s, sidesVal (sentArgs a pv sp bytes) r s = sidesVal a r s
  | 0 => rfl
  | s + 1 => by
    rw [sidesVal, sidesVal, sidesVal_sent s]
    rfl

theorem sidesRun_sent : ∀ s, sidesRun (sentArgs a pv sp bytes) r s = sidesRun a r s
  | 0 => rfl
  | s + 1 => by
    rw [sidesRun, sidesRun, sidesRun_sent s]
    rfl

theorem jobsRun_sent (s j : Nat) : jobsRun (sentArgs a pv sp bytes) r s j = jobsRun a r s j := by
  rw [jobsRun, jobsRun, sidesRun_sent]
  rfl

theorem jcF_sent [Kraken.Labels] {m0 : MachineData} {s j : Nat} {cs0 cs : List ColumnClaim} {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d : MachineData} : JcF m0 (sentArgs a pv sp bytes) s j cs0 r cs L g d ↔ JcF m0 a s j cs0 r cs L g d := by
  unfold JcF JbF
  rw [sidesVal_sent]
  rfl

theorem jmF_sent [Kraken.Labels] {m0 : MachineData} {s j : Nat} {cs : List ColumnClaim} {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d : MachineData} : JmF m0 (sentArgs a pv sp bytes) s j r cs L g d ↔ JmF m0 a s j r cs L g d :=
  exists_congr fun _ ↦ and_congr jcF_sent Iff.rfl

end

/-- The words that the seam keeps: those of the loop's head and of the jobs. -/
theorem seamWs_ok : ∀ s < 3, ∀ w ∈ headWs s ++ jobsW, w.r = 0 ∧ w.n = 8 ∧ 8 ≤ w.off ∧ w.off + 8 ≤ 2416 ∧ clear [(272, 296)] (w.off - 8) = true ∧ clear [(1248, 1272)] (w.off - 8) = true ∧
    (match w.v with
    | .var j => decide (31 ≤ j ∧ j < 144)
    | .ptr r _ => decide (r ≤ 1)
    | .lit _ => true
    | v => v == adS (.var 82) (.bin .shl .W64 (.var 83) (.lit 4))) = true := by decide +kernel

theorem cJs_bounds (s : Nat) : (cJs s).bounds = alignD := rfl

section
variable [Kraken.Labels] {c : Call} {o : Origin} {w zeta : List E} {beta : E} {sp sp' : Sponge} {bytes bytes' : List UInt8} {s j : Nat} {fs : List (Array BusForm)} {cs : List ColumnClaim}

omit [Kraken.Labels] in
theorem jobs_bytes (cs : List ColumnClaim) : ((cs.map (·.value)).flatMap E.toBytes).length = 24 * cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [List.map_cons, List.flatMap_cons, List.length_append, ih, ProverAsm.Bus.X64.LayoutTables.E_toBytes_length, List.length_cons]; omega

/-- **The proof is short** at a job. -/
theorem AtEntry.jobs_short (hE : AtEntry c) (hM : DecModel c.a o w beta zeta sp bytes) (hs : s < 3) (hrun : transcriptRun (jobsRun c.a (w, beta, zeta) s j) sp = some ((fs, cs), sp', bytes')) :
    (c.a.ps.proof ++ (bytes ++ bytes')).length < 2 ^ 61 := by
  unfold DecModel at hM
  rw [prefix_eq] at hM
  obtain ⟨x, hx, e⟩ := run_ret hM
  obtain ⟨rfl, rfl, rfl⟩ : w = x.w ∧ beta = x.beta ∧ zeta = x.point := by simpa using e
  rw [jobsRun, transcriptRun_bind] at hrun
  rcases h1 : transcriptRun (sidesRun c.a (x.w, x.beta, x.point) s) sp with _ | ⟨⟨fs0, cs0⟩, sp1, b1⟩ <;> rw [h1] at hrun
  · cases hrun
  rw [Option.bind_some] at hrun
  simp only [transcriptRun_bind, evalJobs_run, Option.bind_some, transcriptRun, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrun
  obtain ⟨-, -, hb⟩ := hrun
  have hat : transcriptRun (sidesAt c.a s) o.sponge = some ((x, fs0, cs0), sp1, bytes ++ b1) := by
    rw [sidesAt, transcriptRun_bind, hx, Option.bind_some, transcriptRun_bind, h1]
    simp [transcriptRun]
  have l1 := hE.sidesAt_length (by omega) hat
  have h5 : busSends c.a.L 3 = busSends c.a.L 2 + (1 + 2 * busBits + 1) := rfl
  have l2 := hE.short (bytes := bytes ++ b1) (by omega)
  have l3 : (sideJobs c.a (x.w, x.beta, x.point) s cs0).length ≤ 16 * min (sideBlks c.a s).length 3 := blocksRun_len hs _ (Nat.le_refl _)
  have l4 := jobs_bytes (jobClaims c.a.colsA x.point ((sideJobs c.a (x.w, x.beta, x.point) s cs0).take j))
  have l5 : (jobClaims c.a.colsA x.point ((sideJobs c.a (x.w, x.beta, x.point) s cs0).take j)).length ≤ 48 := by
    simp only [jobClaims, List.length_map, List.length_take]
    omega
  rw [← hb]
  simp only [List.length_append, List.length_nil] at l2 l4 ⊢
  omega

end

section
variable [Host] {k S0 Sw : Nat} {offS : Nat} {c : Call} {s0 st : MachineState} {o : Origin} {s j : Nat}

omit [Host] in
theorem live_congr {a : BalanceArgs} {g g' : Nat → BitVec 64} (hg : ∀ i, LoopG i ∨ i = 54 → g' i = g i) : liveB a g' = liveB a g :=
  List.map_congr_left fun i hi ↦ by
    have e : liveN a g' i = liveN a g i := by unfold liveN; rw [hg 54 (.inr rfl)]
    rw [e, hg i (.inl (liveGhosts_still i hi))]

/-- The frame's base at a cut of the loop. -/
theorem base_at {m1 : MachineData} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {C : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {rel : Option (BitVec 64 → Prop)}
    (hA : At2 k (here c.m0 m1) fsz Out H C P g st rel) : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := by
  rw [show rspOf c.m0 = rspOf (here c.m0 m1) from rfl, ← hA.fixed.base]
  bv_omega

omit [Host] in
/-- A word of the seam has the same value under ghosts that agree. -/
theorem seam_eval [Kraken.Labels] {e e' : Env} {v : Sym} (h0 : e'.base 0 = e.base 0) (h1 : e'.base 1 = e.base 1) (hg : ∀ j, 31 ≤ j → j < 144 → e'.vars j = e.vars j)
    (hv : (match v with
      | .var j => decide (31 ≤ j ∧ j < 144)
      | .ptr r _ => decide (r ≤ 1)
      | .lit _ => true
      | v => v == adS (.var 82) (.bin .shl .W64 (.var 83) (.lit 4))) = true) : v.eval e' = v.eval e := by
  have fin : v == adS (.var 82) (.bin .shl .W64 (.var 83) (.lit 4)) → v.eval e' = v.eval e := fun hx ↦ by
    rw [eq_of_beq hx]
    have a1 := hg 82 (by decide) (by decide)
    have a2 := hg 83 (by decide) (by decide)
    simp only [Sym.eval, a1, a2]
  cases v with
  | var j => exact hg j (of_decide_eq_true hv).1 (of_decide_eq_true hv).2
  | ptr r n =>
    have hr : r ≤ 1 := of_decide_eq_true hv
    show e'.base r + _ = e.base r + _
    interval_cases r
    · rw [h0]
    · rw [h1]
  | lit n => rfl
  | _ => exact fin hv

omit [Host] in
/-- A scalar's words in the frame. -/
theorem limb_bytes {d : DataMem} {m0 : MachineData} {x : E} (h : BytesAt d (bf m0 1248) x.toBytes) {t : Nat} (ht : t < 3) {i : Nat} (hi : i < 8) : d.get? (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 (1256 + 8 * t + i)) = some (Sym.byteOf (limbX x t) i) := by
  have hl : 8 * t + i < x.toBytes.length := by rw [ProverAsm.Bus.X64.LayoutTables.E_toBytes_length]; omega
  have h1 := h (8 * t + i) hl
  have h2 := ProverAsm.Transcript.X64Tier.ObserveSite.limbX_byte x t ht i hi
  rw [List.getElem?_eq_getElem hl] at h2
  rw [show rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 (1256 + 8 * t + i) = bf m0 1248 + BitVec.ofNat 64 (8 * t + i) by rw [← bf_slot, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega, h1, h2]

/-- **The cut after `send`**, from the words of the cut at the job's column, which the three calls leave, and the value's. `m1` is the entry of the cut before, `st` that cut, `st3` the state after `send`. -/
theorem seam_cut {m1 : MachineData} {st3 : MachineState} {σ3 : RtState} {lines : Nat → BitVec 64 × Nat} {R : List (BitVec 64 × Nat)} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8} {g g3 : Nat → BitVec 64} {x : E} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P P3 : (Nat → BitVec 64) → MachineData → Prop} {rel rel3 : Option (BitVec 64 → Prop)}
    (hE : AtEntry c) (hs : s < 3) (hSf : fsz ≤ c.S) (hb4 : Body c σ3 lines (psBlocks c pv ++ R) 0 st3.data) (hst4 : Sent c pv sp bytes σ3 st3.data) (hA : At2 k (here c.m0 m1) fsz Out H (cJc s) P g st rel) (h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz)
    (hlow : ∀ i < 31, g3 i = startG (here c.m0 st3.data) i) (hg3 : ∀ j, 31 ≤ j → j < 144 → g3 j = g j) (hpc : st3.pc = Host.addrOf (k + 5284))
    (hregs : reg st3.data .rbx = g3 55 ∧ reg st3.data .r13 = g3 143 ∧ reg st3.data .rbp = g3 141 ∧ reg st3.data .r12 = g3 142) (hval : BytesAt st3.data.dmem (bf c.m0 1248) x.toBytes) (limb : ∀ t < 3, g3 (144 + t) = limbX x t)
    (frame : ∀ o, 8 ≤ o → o + 8 ≤ 2416 → clear [(272, 296)] (o - 8) = true → clear [(1248, 1272)] (o - 8) = true → ∀ i < 8, st3.data.dmem.get? (rspOf c.m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 (o + i)) = st.data.dmem.get? (rspOf c.m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 (o + i)))
    (hP : P3 g3 st3.data) : At2 k (here c.m0 st3.data) fsz (Quiet (countRt R σ3) c.S (sentArgs c.a pv sp bytes) (here c.m0 st3.data)) (Hp (countRt R σ3) (here c.m0 st3.data)) (cJs s) P3 g3 st3 rel3 := by
  have h17' : g3 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := (hlow 17 (by decide)).trans (startG_low (by decide))
  have b0 : ((cJc s).envAt k g st.data).base 0 = rspOf c.m0 - BitVec.ofNat 64 fsz := Env.base_eq (Decompose.region0 (c := cJc s) rfl h17)
  have b0' : ((cJs s).envAt k g3 st3.data).base 0 = rspOf c.m0 - BitVec.ofNat 64 fsz := h17'
  have b1 : ((cJs s).envAt k g3 st3.data).base 1 = ((cJc s).envAt k g st.data).base 1 := by
    show g3 5 = g 5
    rw [hlow 5 (by decide)]
    exact ((startG_low (by decide)).trans (fixedG_reg _ fsz .rdi)).trans (hA.fixed.regs .rdi).symm
  have hwords : (cJs s).words = baseW ++ (headWs s ++ (jobsW ++ valW)) := by
    show (cD s).words ++ jobsW ++ valW = _
    rw [cD_words]
    simp only [List.append_assoc]
  refine hb4.atCut (C := cJs s) (W := headWs s ++ (jobsW ++ valW)) hE hst4 (Counts.all hb4) hSf hlow (fun w hw ↦ ?_) hpc rfl rfl (fun p hp ↦ ?_) hwords rfl rfl rfl (fun q hq ↦ ?_) (fun w hw i hi ↦ ?_) hP
  · rw [← List.append_assoc] at hw
    rcases List.mem_append.mp hw with hw | hw
    · exact ⟨(seamWs_ok s hs w hw).1, (seamWs_ok s hs w hw).2.1⟩
    · simp only [valW, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  · have hp : p ∈ [((.rsp : Reg64), Sym.ptr 0 8), (.rbx, .var 55), (.r13, .var 143), (.rbp, .var 141), (.r12, .var 142)] := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact hb4.rsp_at (C := cJs s) rfl h17'
    · exact hregs.1
    · exact hregs.2.1
    · exact hregs.2.2.1
    · exact hregs.2.2.2
  · rw [cJs_bounds] at hq
    exact alignD_ok (hb4.enter hE hst4 (Counts.all hb4)) hSf (Decompose.region0 (c := cJs s) rfl h17') q hq
  · rw [← List.append_assoc] at hw
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := seamWs_ok s hs w hw
      have hmem : w ∈ (cJc s).words := by
        show w ∈ (cD s).words ++ jobsW ++ []
        rw [cD_words, List.append_nil, List.append_assoc]
        exact List.mem_append_right _ hw
      have k1 := hA.m.known w hmem i (by omega)
      rw [w1, b0] at k1
      refine (frame w.off w3 w4 w5 w6 i hi).trans (k1.trans ?_)
      rw [seam_eval (b0'.trans b0.symm) b1 hg3 w7]
    · simp only [valW, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact (limb_bytes hval (t := 0) (by decide) hi).trans (by rw [← limb 0 (by decide)]; rfl)
      · exact (limb_bytes hval (t := 1) (by decide) hi).trans (by rw [← limb 1 (by decide)]; rfl)
      · exact (limb_bytes hval (t := 2) (by decide) hi).trans (by rw [← limb 2 (by decide)]; rfl)

omit [Host] in
/-- The words that the seam leaves. -/
theorem seam_frame [Kraken.Labels] {B B' : List (BitVec 64 × Nat)} {m m1 m2 m3 : MachineData} (hE : AtEntry c) (hSf : fsz ≤ c.S) (h3 : Stay c [(272, 296)] B m2 m3) (h2 : Stay c [(1248, 1272)] B' m1 m2)
    (out : ∀ q : BitVec 64, ¬ ((rspOf c.m0).toNat - 2464 ≤ q.toNat ∧ q.toNat < (rspOf c.m0).toNat - 2464 + 8) → m1.dmem.get? q = m.dmem.get? q) (p : Nat) (w3 : 8 ≤ p) (w4 : p + 8 ≤ 2416) (w5 : clear [(272, 296)] (p - 8) = true) (w6 : clear [(1248, 1272)] (p - 8) = true)
    (i : Nat) (hi : i < 8) : m3.dmem.get? (rspOf c.m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 (p + i)) = m.dmem.get? (rspOf c.m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 (p + i)) := by
  have hS : 2464 ≤ c.S := hSf
  have hr := hE.home.rsp
  have e0 : rspOf c.m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 (p + i) = bf c.m0 (p - 8) + BitVec.ofNat 64 i := by
    rw [← bf_slot, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  have hn : (rspOf c.m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 (p + i)).toNat = (rspOf c.m0).toNat - 2464 + (p + i) := by
    have h1 : (rspOf c.m0 - BitVec.ofNat 64 fsz).toNat = (rspOf c.m0).toNat - 2464 := hE.home.sub hS
    rw [toNat_add_ofNat _ _ (by rw [h1]; omega), h1]
  have s1 := out _ (fun hx ↦ by rw [hn] at hx; omega)
  rw [← s1, e0]
  exact (h3.eqs w5 (by omega) i hi).trans (h2.eqs w6 (by omega) i hi)

/-- **The ghosts after a job's value `x`**: the fixed ones of the new entry `d`, the value's words, the others as they were. -/
def seamG [Kraken.Labels] (c : Call) (d : MachineData) (x : E) (g : Nat → BitVec 64) (i : Nat) : BitVec 64 := if i < 31 then startG (here c.m0 d) i else if 144 ≤ i ∧ i < 147 then limbX x (i - 144) else g i

section
variable [Kraken.Labels] {d : MachineData} {x : E} {g : Nat → BitVec 64}

omit [Host] in
theorem seamG_low : ∀ i < 31, seamG c d x g i = startG (here c.m0 d) i := fun _ hi ↦ ite_eq_left hi

omit [Host] in
theorem seamG_limb {t : Nat} (ht : t < 3) : seamG c d x g (144 + t) = limbX x t := by
  unfold seamG
  rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

omit [Host] in
theorem seamG_old (i : Nat) (h1 : 31 ≤ i) (h2 : i < 144 ∨ 147 ≤ i) : seamG c d x g i = g i := by
  unfold seamG
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

end

omit [Host] in
/-- The sides' blocks, at two entries with the same arguments. -/
theorem sideBlocks_here [Kraken.Labels] {m0 m1 m2 : MachineData} (h : stackArg (here m0 m2) 1 = stackArg (here m0 m1) 1) : ∀ l < 3, sideBlocks (here m0 m2) l = sideBlocks (here m0 m1) l := fun l hl ↦ by
  have e : ∀ r, reg (here m0 m2) r = reg (here m0 m1) r := fun _ ↦ rfl
  have hl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  rcases hl with rfl | rfl | rfl
  · simp only [sideBlocks, e]
  · simp only [sideBlocks, e]
  · simp only [sideBlocks, e, h]

omit [Host] in
/-- **The facts after a job's value is sent**, over the present memory `d3` as the entry, from those at the job's column (the memory `d`, the entry `m1`). The steps between leave the loop's blocks. -/
theorem seam_facts [Kraken.Labels] {m1 d d3 : MachineData} {σ3 : RtState} {lines : Nat → BitVec 64 × Nat} {pv : VecHdr} {sp sp' : Sponge} {bytes bytes' : List UInt8} {g : Nat → BitVec 64} {x beta : E} {w zeta : List E} {fs : List (Array BusForm)} {cs cs0 : List ColumnClaim}
    {L : List (BitVec 64 × Nat)} (hE : AtEntry c) (hS : 48 ≤ c.S) (hO : LoopFrom c o) (hs : s < 3) (hM : DecModel c.a o w beta zeta sp bytes) (hSt : StaticAt c.a (here c.m0 m1) w beta zeta g d.dmem) (hG : ∀ i, LoopG i → g i = o.ghosts i)
    (hrun : transcriptRun (jobsRun c.a (w, beta, zeta) s j) sp = some ((fs, cs), sp', bytes')) (hC : ClaimsInP d.dmem (claimsW g ++ L) L g cs) (hF : ∀ l < s, FormsIn d.dmem L (g (78 + l)) (fs.getD l #[])) (hO1 : ∀ l, s < l → l < 3 → Forms.SideOk d.dmem L (g (78 + l)))
    (hX : Exact d.dmem L g cs) (hq : JcF (here c.m0 m1) c.a s j cs0 (w, beta, zeta) cs L g d) (hnw0 : ∀ x ∈ Decompose.jobsW g ++ claimsW g ++ L, NoWrap x.1 x.2) (args : ∀ i, 1 ≤ i → i ≤ 8 → stackArg (here c.m0 d3) i = stackArg (here c.m0 m1) i)
    (same : OwnSame (Decompose.jobsW g ++ claimsW g ++ L ++ liveB c.a g) d.dmem d3.dmem) (hx : x = mleK (c.a.colsA.getD (jobOf c.a (w, beta, zeta) s cs0 j).1 #[]) (zeta.take (jobOf c.a (w, beta, zeta) s cs0 j).2))
    (hb4 : Body c σ3 lines (psBlocks c pv ++ (Decompose.jobsW g ++ claimsW g ++ L ++ liveB c.a g)) 0 d3) (hst4 : Sent c pv (ProverAsm.Statement.Transcript.observed sp' x) (bytes ++ bytes' ++ x.toBytes) σ3 d3) :
    PJs c.rt c.S (countRt (Decompose.jobsW g ++ claimsW g ++ L ++ liveB c.a g) σ3) (here c.m0 d3) (sentArgs c.a pv (ProverAsm.Statement.Transcript.observed sp' x) (bytes ++ bytes' ++ x.toBytes)) o s j (seamG c d3 x g) d3 := by
  obtain ⟨⟨hcs, hj, hFb, hJ, h143, hmu, hv0⟩, h142, h141, hcol, hκ, h148⟩ := hq
  have hg3 := seamG_old (c := c) (d := d3) (x := x) (g := g)
  have cover := hO.cover hG hSt
  have keepS : ∀ x ∈ staticRegs c.a w zeta g, RegKept d d3 x.1 x.2 := fun x hx i hi ↦ by
    obtain ⟨j, hj, e1, e2⟩ := cover x hx
    rw [e1]
    exact same _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, hj, rfl⟩)) _ (inRange_lt' (Nat.lt_of_lt_of_le hi e2))
  have hlow := seamG_low (c := c) (d := d3) (x := x) (g := g)
  have hG3 : ∀ i, LoopG i → (seamG c d3 x g) i = o.ghosts i := fun i hi ↦ (hg3 i hi.1 (.inl (by have := hi.2.1; omega))).trans (hG i hi)
  have h17' : (seamG c d3 x g) 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := (hlow 17 (by decide)).trans (startG_low (by decide))
  have eW : Decompose.jobsW (seamG c d3 x g) = Decompose.jobsW g := by unfold Decompose.jobsW; rw [hg3 84 (by decide) (by decide), hg3 82 (by decide) (by decide)]
  have eC : claimsW (seamG c d3 x g) = claimsW g := by unfold claimsW; rw [hg3 34 (by decide) (by decide), hg3 35 (by decide) (by decide)]
  have eL : liveB c.a (seamG c d3 x g) = liveB c.a g := live_congr fun i hi ↦ hi.elim (fun hi ↦ hg3 i hi.1 (.inl (by have := hi.2.1; omega))) fun hi ↦ hg3 i (by omega) (by omega)
  have hnw : ∀ b ∈ Decompose.jobsW (seamG c d3 x g) ++ claimsW (seamG c d3 x g) ++ L, NoWrap b.1 b.2 := by rw [eW, eC]; exact fun x hx ↦ hnw0 x hx
  have hkb : ∀ q, InBlk (Decompose.jobsW (seamG c d3 x g) ++ claimsW (seamG c d3 x g) ++ L) q → d3.dmem.get? q = d.dmem.get? q := by
    rw [eW, eC]
    rintro q ⟨b, hb, h1, h2⟩
    exact same b (List.mem_append_left _ hb) q ((inRange_iff (hnw0 b hb)).mpr ⟨h1, h2⟩)
  have hSt2 : StaticAt c.a (here c.m0 d3) w beta zeta g d3.dmem := StaticAt.keep (md := d) (md' := d3) hSt keepS (sideBlocks_here (args 1 (by decide) (by decide))) (args 4 (by decide) (by decide))
  have hSt3 : StaticAt c.a (here c.m0 d3) w beta zeta (seamG c d3 x g) d3.dmem := hSt2.congr fun i h1 h2 ↦ hg3 i h1 (.inl h2)
  have hJm3 : JmF (here c.m0 d3) c.a s j (w, beta, zeta) cs L (seamG c d3 x g) d3 := by
    refine JmF.frame hnw hkb ⟨cs0, ⟨JbF.keep (g := g) (fun i hi ↦ ?_) rfl ⟨hcs, hj, hFb, hJ, h143, hmu, hv0⟩, ?_, ?_, hcol, hκ, ?_⟩, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      exact hg3 i (by omega) (.inl (by omega))
    · rw [hg3 142 (by decide) (by decide)]; exact h142
    · rw [hg3 141 (by decide) (by decide)]; exact h141
    · rw [hg3 148 (by decide) (by decide), args 2 (by decide) (by decide)]; exact h148
    · rw [show (seamG c d3 x g) 144 = limbX x 0 from seamG_limb (t := 0) (by decide), show (seamG c d3 x g) 145 = limbX x 1 from seamG_limb (t := 1) (by decide), show (seamG c d3 x g) 146 = limbX x 2 from seamG_limb (t := 2) (by decide), ← E_words, hx]
  have hjv : jobVal c.a s j (w, beta, zeta) cs = x := (jobVal_eq hcs hj).trans hx.symm
  have hside : ∀ l < 3, (seamG c d3 x g) (78 + l) = g (78 + l) := fun l hl ↦ hg3 _ (by omega) (.inl (by omega))
  have hFm : ∀ l < 3, (g (78 + l), 432) ∈ L := fun l hl ↦ by
    rcases Nat.lt_trichotomy l s with h1 | rfl | h1
    · exact (hF l h1).1
    · exact hFb.1
    · exact (hO1 l h1 hl).1
  have hagL : ∀ q, InBlk L q → d3.dmem.get? q = d.dmem.get? q := fun q hq ↦ hkb q hq.right
  have hnwL : ∀ x ∈ L, NoWrap x.1 x.2 := fun x hx ↦ hnw x (List.mem_append_right _ hx)
  have hnwC : ∀ x ∈ claimsW g ++ L, NoWrap x.1 x.2 := fun x hx ↦ hnw x (by rw [eC, List.append_assoc]; exact List.mem_append_right _ hx)
  have hagC : ∀ q, InBlk (claimsW g ++ L) q → d3.dmem.get? q = d.dmem.get? q := fun q hq ↦ hkb q (by rw [eC, List.append_assoc]; exact hq.right)
  have hC3 : ClaimsInP d3.dmem (claimsW (seamG c d3 x g) ++ L) L (seamG c d3 x g) cs := by
    have := hC.keep hnwC hagC fun x hx ↦ List.mem_append_right _ hx
    rw [eC]
    unfold ClaimsInP at this ⊢
    rw [hg3 34 (by decide) (by decide), hg3 35 (by decide) (by decide), hg3 36 (by decide) (by decide)]
    exact this
  have eB : Decompose.jobsW g ++ claimsW g ++ L ++ liveB c.a g = Decompose.jobsW (seamG c d3 x g) ++ claimsW (seamG c d3 x g) ++ L ++ liveB c.a (seamG c d3 x g) := by rw [eW, eC, eL]
  rw [eB] at hb4 ⊢
  have h303 : (seamG c d3 x g) 30 = balancePs c.m0 := by
    have := Forms.args_ofNat (hb4.enter hE hst4 (Counts.all hb4)) (fun k hk ↦ hlow (23 + k) (by omega) : ArgsG (seamG c d3 x g) (here c.m0 d3)) (k := 7) (by decide)
    rw [hb4.stackArg hE (by decide) (by decide)] at this
    exact this
  exact PSideG.script (fun r sp x h ↦ by rw [jobsRun_sent]; exact h) (fun r sp fs cs sp' bs L _ h ↦ jmF_sent.mpr h) <|
    hb4.loopFacts (W := Decompose.jobsW) (C := claimsW) (O := sentJ c.a s j) hE hO hst4 hS (fun k hk ↦ hlow (23 + k) (by omega)) hG3 h303 hM hSt3 hrun (by show _ = ProverAsm.Statement.Transcript.observed sp' (jobVal c.a s j (w, beta, zeta) cs); rw [hjv])
      (by show _ = bytes ++ (bytes' ++ (jobVal c.a s j (w, beta, zeta) cs).toBytes); rw [hjv, List.append_assoc]) hC3 (fun l hl ↦ by rw [hside l (by omega)]; exact (hF l hl).keep hnwL hagL)
      (fun l h1 h2 ↦ by rw [hside l h2]; exact Decompose.SideOk.keep hnwL hagL (hO1 l h1 h2)) (hX.keep hnwC hagC hFm hC.2.2.1 hside (hg3 35 (by decide) (by decide))) hJm3

/-- **A job's value computed, observed and sent.** -/
theorem jobSeam (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hS : busStack S0 ≤ c.S) (hbud : c.rt.budget = S0) (ho : c.sc.off = offS) (hE : AtEntry c) (hp : Placed balanceCode k) (hO : LoopFrom c o) (hs : s < 3) (hr : Reaches s0 st)
    (h : Over k c (cJc s) (fun σ m a ↦ PJc c.rt c.S σ m a o s j) st) :
    Eventually (step1 Host.exe) (fun st' ↦ Over k c (cJs s) (fun σ m a ↦ PJs c.rt c.S σ m a o s j) st' ∨ BalanceRefused k s0 st') st := by
  have hS1 : S0 + 73728 ≤ c.S := hS
  have hfz : fsz = 2464 := rfl
  have hSf : fsz ≤ c.S := by omega
  have H := hE.home
  have hrl := H.rsp
  obtain ⟨m1, σ1, lines, R, pv, sp1, bytes1, hb1, hs1, g, hA⟩ := h
  have hP := hA.p
  obtain ⟨hdf, hin, hag, σ, ⟨hrt, hsin, w, beta, zeta, sp, bytes, hM, hDS, hDL, fs, cs, sp', bytes', L, hrun, hT, hWf, hBl, hC, hF, ⟨hO1, hX⟩, cs0, hq⟩⟩ := hP
  have hen := hb1.enter hE hs1 (Counts.all hb1)
  have h30 : g 30 = balancePs c.m0 := by
    have := Forms.args_ofNat hen hag (k := 7) (by decide)
    rw [hb1.stackArg hE (by decide) (by decide)] at this
    exact this
  have h24 : g 24 = BitVec.ofNat 64 (stackArg c.m0 2) := by
    have := Forms.args_ofNat hen hag (k := 1) (by decide)
    rwa [hb1.stackArg hE (by decide) (by decide)] at this
  have h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := base_at hA
  have hG : ∀ i, LoopG i → g i = o.ghosts i := let ⟨_, _, _, _, _, h⟩ := hT; h
  have hreg : (cJc s).S.reg .rsp = some (.ptr 0 8) := rfl
  obtain ⟨pv1, hb, hst⟩ := hb1.loopBack hE hs1 hSf hA rfl rfl (fun w hw ↦ by simp [cJc, jCut, cD, baseW, hw]) rfl hreg hdf hrt hsin hDL hBl hT hWf.2 hO.proof h30 hO.inj
  have h0 : ((cJc s).envAt k g st.data).regions[0]? = some (rspOf c.m0 - BitVec.ofNat 64 fsz, fsz + 72) := Decompose.region0 (c := cJc s) rfl h17
  refine cJc_walk hp hs hA fun {lf st1} hok hl hstop hregs hr1 ↦ ?_
  have hm := hl.1
  obtain ⟨-, -, -, hrsp⟩ := leafOk_call_low hok
  have hws : lf.S.mem = [⟨0, 0, 8, .retAddr⟩] := leafOk_call_ws (c := cbM s) rfl hok
  have hw : writesWithin lf.S [(0, 0, 8)] = true := by unfold writesWithin; rw [hws]; decide
  have hrsp1 : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 fsz := call_rsp hA rfl hm hrsp
  -- what the walk to the call writes
  have out := fun q hn ↦ hm.sameOutside_within hA.wf hw q hn
  have ho1 : ∀ q : BitVec 64, (∃ r ∈ [((0 : Nat), 0, 8)], ∃ b n, ((cJc s).envAt k g st.data).regions[r.1]? = some (b, n) ∧ b.toNat + r.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + r.2.2) → (rspOf c.m0).toNat - 2464 ≤ q.toNat ∧ q.toNat < (rspOf c.m0).toNat - 2464 + 8 := by
    rintro q ⟨r, hr, b, n, hb, h2, h3⟩
    rw [List.mem_singleton] at hr
    subst hr
    rw [h0] at hb
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb)
    dsimp only at h2 h3
    rw [H.sub hSf, hfz] at h2 h3
    omega
  have out1 : ∀ q : BitVec 64, ¬ ((rspOf c.m0).toNat - 2464 ≤ q.toNat ∧ q.toNat < (rspOf c.m0).toNat - 2464 + 8) → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hn ↦ out q fun hx ↦ hn (ho1 q hx)
  have below : ∀ q, st1.data.dmem.get? q ≠ st.data.dmem.get? q → Below c.S c.m0 q := fun q hne ↦ by
    have := ho1 q (Classical.byContradiction fun hn ↦ hne (out q hn))
    have h2 := H.sub (n := c.S) le_rfl
    show (q - (rspOf c.m0 - BitVec.ofNat 64 c.S)).toNat < c.S - 48
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h2]; omega)), h2]
    omega
  obtain ⟨hps1, hown1⟩ := hb.still hE (by omega) fun q hne ↦ .inr (.inr (below q hne))
  have hb2 : Body c σ lines (psBlocks c pv1 ++ (Decompose.jobsW g ++ claimsW g ++ L ++ liveB c.a g)) 8 st1.data :=
    hb.walk hE (by omega) hrsp1 hm.df (hm.kept_ro hA.wf) (W := Below c.S c.m0) (fun q hn ↦ Classical.byContradiction fun hne ↦ hn (below q hne)) fun q hq ↦ below_mine hE (by omega) hq
  have hst1 : Sent c pv1 sp' (bytes ++ bytes') σ st1.data := hst.keep (fun _ _ h ↦ h) hps1 fun b hb ↦ hown1 b (List.mem_append_left _ hb)
  -- the call's arguments
  have arg : ∀ {r v}, (r, v) ∈ (cbM s).args → reg st1.data r = v.eval ((cJc s).envAt k g st.data) := fun {r v} hx ↦ hm.regs r v (leafOk_call_arg hok hx)
  have hq : JcF (here c.m0 m1) c.a s j cs0 (w, beta, zeta) cs L g st.data := jcF_sent.mp hq
  obtain ⟨⟨hcs, hj, hFb, hJ, h143, hmu, hv0⟩, h142, h141, hcol, hκ, h148⟩ := id hq
  set J := jobOf c.a (w, beta, zeta) s cs0 j with hJd
  have hJm : J ∈ sideJobs c.a (w, beta, zeta) s cs0 := by
    rw [hJd, jobOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    exact List.getElem_mem hj
  have hcol : J.1 < c.a.cols.length := hcol
  have hκ : J.2 ≤ zeta.length := hκ
  have hsz : c.a.cols[J.1].length = 2 ^ J.2 := by
    have := sideJobs_size hE.call.honest hs hJm
    unfold SizeOk at this
    simpa [BalanceArgs.colsA, Array.getD_eq_getD_getElem?, List.getElem?_eq_getElem hcol] using this
  have hκ63 : J.2 ≤ 63 := by
    have h1 := (hE.com_in hcol).1.1
    unfold NoWrap at h1
    rw [hsz] at h1
    by_contra hn
    have : 2 ^ 64 ≤ 2 ^ J.2 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hrun : transcriptRun (jobsRun c.a (w, beta, zeta) s j) sp = some ((fs, cs), sp', bytes') := by rw [← jobsRun_sent]; exact hrun
  -- the column's slice
  have hcols : ColsAt st.data.dmem (BitVec.ofNat 64 (stackArg c.m0 2)) c.a.colBufs c.a.cols := (hE.call.inputs.stable _ fun q hq ↦ hb.inputs hE hq).2.2.2.2.2.2.1
  obtain ⟨c1, c2, -⟩ := hcols.2.2 J.1 hcol
  have b8 : ((cJc s).envAt k g st.data).base 8 = off (BitVec.ofNat 64 (stackArg c.m0 2)) (16 * J.1) := by
    have e : ((cJc s).envAt k g st.data).base 8 = g 148 := rfl
    rw [e, h148, hb1.stackArg hE (by decide) (by decide)]
  have b0 : ((cJc s).envAt k g st.data).base 0 = rspOf c.m0 - BitVec.ofNat 64 fsz := Env.base_eq h0
  have hdi : reg st1.data .rdi = bf c.m0 1248 := by
    rw [arg (r := .rdi) (v := .ptr 0 1256) (by simp [cbM]), ← bf_slot]
    show ((cJc s).envAt k g st.data).base 0 + BitVec.ofInt 64 1256 = _
    rw [b0]
    exact congrArg _ (by decide)
  have hsi : reg st1.data .rsi = c.a.colBufs.getD J.1 0 := by
    rw [arg (r := .rsi) (v := .load 8 0 8) (by simp [cbM])]
    show ((cJc s).envAt k g st.data).load 8 0 8 = _
    rw [load8 b8 (o := 0) (by rw [off_zero]; exact c1), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hdx : (reg st1.data .rdx).toNat = 2 ^ J.2 := by
    rw [arg (r := .rdx) (v := .load 8 8 8) (by simp [cbM])]
    show (((cJc s).envAt k g st.data).load 8 8 8).toNat = _
    rw [load8 b8 (o := 8) (by rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact c2), BitVec.toNat_ofNat, Nat.mod_eq_of_lt c2.1, hsz]
  have hcx : reg st1.data .rcx = g 55 := arg (r := .rcx) (v := .var 55) (by simp [cbM])
  have h8 : (reg st1.data .r8).toNat = J.2 := by
    rw [arg (r := .r8) (v := .var 141) (by simp [cbM])]
    exact h141
  -- the data of the parts before
  have hSt : StaticAt c.a (here c.m0 m1) w beta zeta g st.data.dmem := hDS.at
  have cover := hO.cover hG hSt
  have keepS : ∀ {d d' : MachineData}, OwnSame (Decompose.jobsW g ++ claimsW g ++ L ++ liveB c.a g) d.dmem d'.dmem → ∀ x ∈ staticRegs c.a w zeta g, RegKept d d' x.1 x.2 := fun ho x hx i hi ↦ by
    obtain ⟨j, hj, e1, e2⟩ := cover x hx
    rw [e1]
    exact ho _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, hj, rfl⟩)) _ (inRange_lt' (Nat.lt_of_lt_of_le hi e2))
  have right : ∀ {d d' : DataMem} {pv : VecHdr}, OwnSame (psBlocks c pv ++ (Decompose.jobsW g ++ claimsW g ++ L ++ liveB c.a g)) d d' → OwnSame (Decompose.jobsW g ++ claimsW g ++ L ++ liveB c.a g) d d' := fun ho b hb ↦ ho b (List.mem_append_right _ hb)
  have hz1 : EsAt st1.data.dmem (g 55) zeta := esAt_keep (keepS (right hown1) (g 55, 24 * zeta.length) (by simp [staticRegs])) hSt.1.1
  have hl2 := hl.2.2
  rw [hstop] at hl2
  have hmle := hb2.mleJob (k := k) (i := 5274) hB hS hbud ho hE hst1 (z := g 55) (zn := 24 * (g 54).toNat) (List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨55, by decide, rfl⟩)))
    (Nat.mul_le_mul_left _ hSt.1.2.2.1) hz1 hκ hκ63 hcol hsz hl2.1 hl2.2 hdi hsi hdx hcx h8 (hr.trans hr1)
  refine (eventually_reaches hmle).bind fun st2 ⟨hx, hr2⟩ ↦ ?_
  rcases hx with ⟨hpc2, σ2, lines2, hb3, hst3, stay2, hreg2, hval⟩ | hx
  swap
  · exact .done _ (.inr hx)
  refine (hb3.jobSent hB hS hE hp hst3 (hE.jobs_short hM hs hrun) hval hpc2 ((hr.trans hr1).trans hr2)).mono fun st3 hx ↦ ?_
  rcases hx with ⟨hpc3, pv3, σ3, hb4, hst4, stay3, hreg3⟩ | hx
  swap
  · exact .inr hx
  refine .inl ?_
  have same : OwnSame (Decompose.jobsW g ++ claimsW g ++ L ++ liveB c.a g) st.data.dmem st3.data.dmem := fun b hb q hq ↦ (stay3.own b hb q hq).trans ((right stay2.own b hb q hq).trans (right hown1 b hb q hq))
  have args : ∀ i, 1 ≤ i → i ≤ 8 → stackArg (here c.m0 st3.data) i = stackArg (here c.m0 m1) i := fun i h1 h2 ↦ (hb4.stackArg hE h1 h2).trans (hb1.stackArg hE h1 h2).symm
  obtain ⟨x, hx⟩ : ∃ x, x = mleK (c.a.colsA.getD J.1 #[]) (zeta.take J.2) := ⟨_, rfl⟩
  rw [← hx] at hval hst4
  have hfacts := seam_facts hE (by omega) hO hs hM hSt hG hrun hC hF hO1 hX hq (fun x hx ↦ (hBl.2 x hx).2.1.2.1) args same hx hb4 hst4
  have hlow := seamG_low (c := c) (d := st3.data) (x := x) (g := g)
  have hg3 := seamG_old (c := c) (d := st3.data) (x := x) (g := g)
  have limb : ∀ t < 3, seamG c st3.data x g (144 + t) = limbX x t := fun t ht ↦ seamG_limb ht
  -- the cut
  simp only [cJcRegs, Bool.and_eq_true, beq_iff_eq] at hregs
  obtain ⟨⟨⟨r1, r2⟩, r3⟩, r4⟩ := hregs
  have regs3 : ∀ {r : Reg64} {v : Sym}, lf.S.reg r = some v → calleeSaved r = true → r ≠ .rsp → reg st3.data r = v.eval ((cJc s).envAt k g st.data) := fun {r v} h1 h2 h3 ↦ (hreg3 r h2 h3).trans ((hreg2 r h2).trans (hm.regs r v h1))
  have h143' := regs3 r2 rfl (by decide)
  have hregs3 : reg st3.data .rbx = (seamG c st3.data x g) 55 ∧ reg st3.data .r13 = (seamG c st3.data x g) 143 ∧ reg st3.data .rbp = (seamG c st3.data x g) 141 ∧ reg st3.data .r12 = (seamG c st3.data x g) 142 :=
    ⟨(regs3 r1 rfl (by decide)).trans (hg3 55 (by decide) (by decide)).symm, h143'.trans ((BitVec.add_zero _).trans (hg3 143 (by decide) (by decide)).symm), (regs3 r3 rfl (by decide)).trans (hg3 141 (by decide) (by decide)).symm,
      (regs3 r4 rfl (by decide)).trans (hg3 142 (by decide) (by decide)).symm⟩
  have hval3 : BytesAt st3.data.dmem (bf c.m0 1248) x.toBytes := (stay3.eqs (o := 1248) (n := 24) (by decide) (by decide)).bytes (by rw [ProverAsm.Bus.X64.LayoutTables.E_toBytes_length]) hval
  have frame := seam_frame hE hSf stay3 stay2 out1
  exact ⟨st3.data, σ3, lines2, _, pv3, _, _, hb4, hst4, seamG c st3.data x g, seam_cut hE hs hSf hb4 hst4 hA h17 hlow (fun j h1 h2 ↦ hg3 j h1 (.inl h2)) hpc3 hregs3 hval3 limb frame hfacts⟩

end

#guard_axioms jobSeam

end

end ProverAsm.Bus.X64.Balance.CutState
