module

public import ProverX64V3Clmul.KeccakGkr.Prove.MidState
public import ProverX64V3Clmul.KeccakGkr.Prove.MidB.Alloc
public import ProverX64V3Clmul.KeccakGkr.Prove.Claim
public import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `Witness::prove`'s first claim cloned (x86-64)

From `eq`'s buffer dropped (`c1727`, `P1727`) to the first claim cloned (`c1765`, `P1765`): the
point's `malloc` (`c1735`) and `memcpy` (`c1742`), the weights' `malloc` (`c1748`) and `memcpy`
(`c1757`), then the value moved and `mu`'s `memcpy` through RBP (`c1765`). A null block stops
(directives `1296`, `2619`); the empty point's branch (`1745`) cannot be taken, the point having
`L ≥ 5` entries.

- `P1735`, `P1742`, `P1748`, `P1757`: the facts at the inner cuts;
- `PEnd.ofRun`, `midRun_of`, `PEnd.walkLeaf`: `PEnd` across a stretch that keeps `mu`, `open`'s moved
  arguments and the run's blocks;
- `mallocT_step`, `memcpyT_step`: a call of `malloc` or `memcpy` from a leaf of a cut over `OutT`;
- `s1727`, `s1735`, `s1742`, `s1748`, `s1757`, and `s3_step` (`S3Stmt`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open ProverAsm.Contract.Prove.Cut (RefusedExit)
open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverAsm.Statement (SliceAt F192At)

/-! ## The inner cuts' facts -/

@[expose] public section

variable [Host]

/-- The point's copy's block (ghost `71`, `24 L` bytes). -/
def ptBl71 (c : Call) (g : Nat → BitVec 64) : List Region := [(g 71, 24 * ptLen c)]

/-- **After the point's `malloc`** (`c1735`): its size `24 L` (ghost `104`); the copy (`71`) null,
or a new block of the run. -/
structure P1735 (c : Call)
    (pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim)
    (g : Nat → BitVec 64) (d : MachineData) : Prop where
  g104 : g 104 = BitVec.ofNat 64 (24 * ptLen c)
  val : Val c g
  res : (g 71 = 0 ∧ Host.refuses ∧ PEnd c pl (fun _ ↦ []) g d) ∨
    (g 71 ≠ 0 ∧ (g 71).toNat % 8 = 0 ∧ PEnd c pl (ptBl71 c) g d)

/-- **After the point's `memcpy`** (`c1742`): the copy holds the point. -/
structure P1742 (c : Call)
    (pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim)
    (g : Nat → BitVec 64) (d : MachineData) : Prop where
  pb : PEnd c pl (ptBl71 c) g d
  val : Val c g
  ne71 : g 71 ≠ 0 ∧ (g 71).toNat % 8 = 0
  ptCopy : SliceAt 24 8 (F192At (fun _ ↦ True)) d.dmem (g 71).toNat (pointM c)

/-- **After the weights' `malloc`** (`c1748`): their copy (`73`) null, or a new block of the run. -/
structure P1748 (c : Call)
    (pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim)
    (g : Nat → BitVec 64) (d : MachineData) : Prop where
  val : Val c g
  ne71 : g 71 ≠ 0 ∧ (g 71).toNat % 8 = 0
  ptCopy : SliceAt 24 8 (F192At (fun _ ↦ True)) d.dmem (g 71).toNat (pointM c)
  res : (g 73 = 0 ∧ Host.refuses ∧ PEnd c pl (ptBl71 c) g d) ∨
    (g 73 ≠ 0 ∧ (g 73).toNat % 8 = 0 ∧ PEnd c pl (firstBl c) g d)

/-- **After the weights' `memcpy`** (`c1757`): both copies hold their values. -/
structure P1757 (c : Call)
    (pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim)
    (g : Nat → BitVec 64) (d : MachineData) : Prop where
  pb : PEnd c pl (firstBl c) g d
  val : Val c g
  ne71 : g 71 ≠ 0 ∧ (g 71).toNat % 8 = 0
  ne73 : g 73 ≠ 0 ∧ (g 73).toNat % 8 = 0
  ptCopy : SliceAt 24 8 (F192At (fun _ ↦ True)) d.dmem (g 71).toNat (pointM c)
  wCopy : SliceAt 24 8 (F192At (fun _ ↦ True)) d.dmem (g 73).toNat c.output.weights

end

/-! ## Facts -/

public section

variable [Host] {c : Call}
  {pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
    LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim}

/-- The point's length as the code forms it, `seg_len + (n_log - 4)`. -/
theorem ptLenS_eval {env : Env} (h37 : env.vars 37 = BitVec.ofNat 64 (segment c).length)
    (h31 : env.vars 31 = BitVec.ofNat 64 c.w.shape.nLog) (h4 : 4 ≤ c.w.shape.nLog) :
    ptLenS.eval env = BitVec.ofNat 64 (ptLen c) := by
  simp only [ptLenS, nl4, Sym.eval, BinOp.apply, low_W64, ext_W64, h37, h31]
  rw [BitVec.add_comm (BitVec.ofNat 64 c.w.shape.nLog), ofNat_sub4 h4, ← BitVec.ofNat_add, ptLen]
  congr 1
  omega

theorem firstM_mu_length (he : Entry c) : (firstM c).mu.length = 16 := muM_length he

omit [Host] in
theorem bl2058_congrOn {g g' : Nat → BitVec 64} (hg : ∀ i ∈ [35, 36, 38, 39, 43], g' i = g i) :
    bl2058 g' = bl2058 g := by
  simp only [bl2058, bl2063, bl2066, hg 35 (by simp), hg 36 (by simp), hg 38 (by simp),
    hg 39 (by simp), hg 43 (by simp)]

/-- `PEnd` with another block function agreeing at `g`. -/
theorem PEnd.congrBl {bl bl' : (Nat → BitVec 64) → List Region} {g : Nat → BitVec 64}
    {d : MachineData} (h : PEnd c pl bl g d) (hb : bl' g = bl g) : PEnd c pl bl' g d :=
  { h with run := by rw [hb]; exact h.run }

omit [Host] in
/-- The bytes of a slice of `F192`s at a block's address lie in the block. -/
theorem slice_inRange {b : Region} {n i : Nat} (hn : 24 * n ≤ b.2) (hi : i < 24 * n) :
    InRange b.1 b.2 (BitVec.ofNat 64 b.1.toNat + BitVec.ofNat 64 i) := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact inRange_of_lt _ (by omega)

/-- The bytes of `mu` at code offset `1560` lie in region `0`'s `[1576, 1960)`. -/
theorem mu_inRange (he : Entry c) {i : Nat} (hi : i < 24 * (firstM c).mu.length) :
    InRange (fa c 1576) 384 (BitVec.ofNat 64 (fr c 1560) + BitVec.ofNat 64 i) := by
  rw [firstM_mu_length he] at hi
  rw [fr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact inRange_of_lt _ hi

/-- The point's block among the drops' blocks. -/
theorem pt_mem (he : Entry c) {g : Nat → BitVec 64} (h39 : g 39 = BitVec.ofNat 64 (ptLen c)) :
    (g 38, 24 * ptLen c) ∈ bl2058 g := by
  have hb := ptLen_bounds he
  have ht : (g 39).toNat = ptLen c := by rw [h39, toNat_ofNat_lt (by omega)]
  have hne : g 39 ≠ 0 := fun h0 ↦ by rw [h0] at ht; simp at ht; omega
  rw [bl2058, vecBl_ne hne, ht]
  exact List.mem_append_left _ (List.mem_singleton_self _)

omit [Host] in
/-- The weights' clone's block among the drops' blocks. -/
theorem clone_mem {g : Nat → BitVec 64} : (g 43, 38400) ∈ bl2058 g := by
  rw [bl2058, bl2063]
  exact List.mem_append_right _ List.mem_cons_self

/-- **`PEnd` at a new state**: the run there, `mu` and the drops' blocks' bytes kept, the ghosts the
facts name kept. -/
theorem PEnd.ofRun (he : Entry c) {bl bl' : (Nat → BitVec 64) → List Region}
    {g g' : Nat → BitVec 64} {d d' : MachineData} (h : PEnd c pl bl g d) (hdf : d'.df = false)
    (hg : ∀ i ∈ [30, 31, 37, 38, 39, 43], g' i = g i) (hrun : MidRunT c pl (bl' g') g' d')
    (hag : ∀ p, (InRange (fa c 1576) 384 p ∨ InRegions (bl2058 g) p) →
      d'.dmem.get? p = d.dmem.get? p) :
    PEnd c pl bl' g' d' := by
  have hblk : ∀ b ∈ bl2058 g, ∀ p, InRange b.1 b.2 p → d'.dmem.get? p = d.dmem.get? p :=
    fun b hb p hp ↦ hag p (.inr ⟨b, hb, hp⟩)
  refine ⟨hdf, (hg 30 (by simp)).trans h.g30, (hg 31 (by simp)).trans h.g31,
    (hg 37 (by simp)).trans h.g37, hrun, ?_, ⟨h.pointLen.1, (hg 39 (by simp)).trans h.pointLen.2⟩,
    ?_, h.weightsLen, sliceE_agree h.mu fun i hi ↦ hag _ (.inl (mu_inRange he hi))⟩
  · rw [hg 38 (by simp)]
    exact sliceE_agree h.point fun i hi ↦ hblk _ (pt_mem he h.pointLen.2) _
      (slice_inRange (b := (g 38, 24 * ptLen c)) (by rw [h.pointLen.1]) hi)
  · rw [hg 43 (by simp)]
    exact sliceE_agree h.clone fun i hi ↦ hblk _ clone_mem _
      (slice_inRange (b := (g 43, 38400)) (by rw [h.weightsLen]) hi)

/-- **`MidRunT` at a new state** from its parts: the run there with the blocks `L` in front, the
bytes of `open`'s moved arguments kept. -/
theorem midRun_of {a : OpenMoved} {lines : Nat → BitVec 64 × Nat} {pv : VecHdr} {σ2 : RtState}
    {sp : Sponge} {pf : List UInt8} {L : List Region} {g g' : Nat → BitVec 64}
    {d d' : MachineData} (haeq : a.eq = eqM c) (haai : a.ai = atM c)
    (h58 : bl2058 g' = bl2058 g)
    (hrun : RunT c lines (L ++ (a.taken ++ bl2058 g)) sp pf pv σ2 d')
    (hpos : ∀ b ∈ L ++ (a.taken ++ bl2058 g), 0 < b.2)
    (hdisj : (L ++ (a.taken ++ bl2058 g)).Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2)
    (hmv : MovedAt c a 512 360 d.dmem) (hwh : Whole c pl a 0 (claim0M c) sp pf)
    (hag : ∀ p, (InRange (fa c 512) 24 p ∨ InRange (fa c 360) 72 p) ∨ InRegions a.taken p →
      d'.dmem.get? p = d.dmem.get? p) :
    MidRunT c pl L g' d' := by
  refine ⟨a, lines, pv, σ2, sp, pf, haeq, haai, ?_, ?_, ?_,
    movedAt_held hmv (fun p hp ↦ .inl hp) (fun p hp ↦ .inr hp) (fun b hb ↦ hb) hag, hwh⟩ <;>
    rw [h58] <;> assumption

/-- **`PEnd` across a walk's leaf** whose writes lie in region `0` below `1576` and off `[360, 536)`:
`PEnd` there, the bytes of the blocks `bl g` kept. -/
theorem PEnd.walkLeaf (he : Entry c) {bl : (Nat → BitVec 64) → List Region} {g : Nat → BitVec 64}
    {d d1 : MachineData} {env : Env} (hb0 : env.regions[0]? = some (c.base, 2016))
    (h : PEnd c pl bl g d) {lim : List (Nat × Nat × Nat)}
    (hlim : ∀ q ∈ lim, q.1 = 0 ∧ (q.2.2 ≤ 360 ∨ 536 ≤ q.2.1) ∧ q.2.2 ≤ 1576)
    (hk : Kept d.dmem d1.dmem) (hs : SameOutside d.dmem d1.dmem (InLim env lim))
    (hdf : d1.df = d.df) :
    PEnd c pl bl g d1 ∧ ∀ p, InRegions (bl g) p → d1.dmem.get? p = d.dmem.get? p := by
  have hlim0 : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 2016 := fun q hq ↦
    ⟨(hlim q hq).1, by have := (hlim q hq).2.2; omega⟩
  have hfr : ∀ {o n : Nat}, o + n ≤ 2016 → (∀ q ∈ lim, q.2.2 ≤ o ∨ o + n ≤ q.2.1) → ∀ p,
      InRange (fa c o) n p → d1.dmem.get? p = d.dmem.get? p := fun hon hq p hp ↦
    hs p fun hl ↦ inLim_off he hb0 hon (fun q hq' ↦ ⟨(hlim q hq').1, hq q hq'⟩) hp hl
  obtain ⟨a, lines, pv, σc, sp, pf, haeq, haai, hrun, hpos, hdisj, hmv, hwh⟩ := h.run
  have hbl : ∀ p, InRegions (bl g ++ (a.taken ++ bl2058 g)) p → d1.dmem.get? p = d.dmem.get? p :=
    fun p ⟨b, hb, hin⟩ ↦ hs p fun hl ↦
      he.prov_off ((hrun.blocks b hb).2 p hin) (inLim_stack he hb0 hlim0 hl)
  have h360 := hfr (o := 360) (n := 72) (by norm_num) fun q hq ↦ by have := hlim q hq; omega
  have h512 := hfr (o := 512) (n := 24) (by norm_num) fun q hq ↦ by have := hlim q hq; omega
  have h1576 := hfr (o := 1576) (n := 384) (by norm_num) fun q hq ↦ by have := hlim q hq; omega
  refine ⟨PEnd.ofRun he h (hdf.trans h.df) (fun _ _ ↦ rfl)
      (midRun_of haeq haai rfl (hrun.stackWrite he hk hs fun p hp ↦ inLim_stack he hb0 hlim0 hp)
        hpos hdisj hmv hwh fun p hp ↦ ?_) fun p hp ↦ ?_,
    fun p ⟨b, hb, hin⟩ ↦ hbl p ⟨b, List.mem_append_left _ hb, hin⟩⟩
  · rcases hp with (hp | hp) | ⟨b, hb, hin⟩
    · exact h512 p hp
    · exact h360 p hp
    · exact hbl p ⟨b, List.mem_append_right _ (List.mem_append_left _ hb), hin⟩
  · rcases hp with hp | ⟨b, hb, hin⟩
    · exact h1576 p hp
    · exact hbl p ⟨b, List.mem_append_right _ (List.mem_append_right _ hb), hin⟩

/-- Two blocks of a run apart share no byte. -/
theorem RunT.apartBytes {lines : Nat → BitVec 64 × Nat} {L : List Region} {sp : Sponge}
    {pf : List UInt8} {pv : VecHdr} {σc : RtState} {d : MachineData}
    (h : RunT c lines L sp pf pv σc d) {b b' : Region} (hb : b ∈ L) (hb' : b' ∈ L)
    (hap : Apart b.1 b.2 b'.1 b'.2) {p : BitVec 64} (hp : InRange b.1 b.2 p)
    (hp' : InRange b'.1 b'.2 p) : False :=
  ProverX64V3Clmul.Runtime.not_inRange_of_apart hap
    (h.frame.2.2.1.2.2 b (h.blocks b hb).1).2.1 (h.frame.2.2.1.2.2 b' (h.blocks b' hb').1).2.1
    hp' hp

/-- A frame piece's byte is none of a block of the run's. -/
theorem RunT.frameOff (he : Entry c) {lines : Nat → BitVec 64 × Nat} {L : List Region}
    {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σc : RtState} {d : MachineData}
    (h : RunT c lines L sp pf pv σc d) {p : BitVec 64} (hf : FrameP c p) (hr : InRegions L p) :
    False := by
  obtain ⟨b, hb, hin⟩ := hr
  exact he.prov_off ((h.blocks b hb).2 p hin) (frameP_bytes he hf).1

/-- **`memcpy`'s precondition between two blocks of the run**, apart, from a call of the frame. -/
theorem memcpyPre_blocks (he : Entry c) {lines : Nat → BitVec 64 × Nat} {L : List Region}
    {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σc : RtState} {d : MachineData}
    (h : RunT c lines L sp pf pv σc d) (hr1 : rspOf d = rspOf c.m0 - BitVec.ofNat 64 2000)
    (hst : StackOk d c.S) {b b' : Region} (hb : b ∈ L) (hb' : b' ∈ L)
    (hap : Apart b.1 b.2 b'.1 b'.2) (hdi : reg d .rdi = b.1) (hsi : reg d .rsi = b'.1)
    (hn : (reg d .rdx).toNat ≤ b.2 ∧ (reg d .rdx).toNat ≤ b'.2) (hn0 : 0 < (reg d .rdx).toNat) :
    MemcpyPre d := by
  have hla := h.frame.2.2.1
  have hl := (h.blocks b hb).1
  have hl' := (h.blocks b' hb').1
  have hnw : NoWrap b.1 b.2 := (hla.2.2 b hl).2.1
  have hnw' : NoWrap b'.1 b'.2 := (hla.2.2 b' hl').2.1
  have hsub : ∀ {x : Region}, NoWrap x.1 x.2 → (reg d .rdx).toNat ≤ x.2 → ∀ {p},
      InRange x.1 (reg d .rdx).toNat p → InRange x.1 x.2 p := fun hx hle p hp ↦
    inRange_sub (o := 0) rfl hx (by omega) hp
  refine memcpyPre_mk hst (fun i hi ↦ ?_) (fun i hi ↦ ?_)
    (by rw [hdi]; unfold NoWrap at hnw ⊢; omega) (by rw [hsi]; unfold NoWrap at hnw' ⊢; omega) hn0
    (fun i hi hin ↦ ?_) fun i hi hin ↦ ?_
  · rw [hdi]; exact live_mapped hla hl (inRange_of_lt _ (by omega))
  · rw [hsi]; exact live_mapped hla hl' (inRange_of_lt _ (by omega))
  · rw [hdi, hsi] at hin
    exact h.apartBytes hb hb' hap (hsub hnw hn.1 hin) (inRange_of_lt _ (by omega))
  · rw [hdi] at hin
    exact he.prov_off ((h.blocks b hb).2 _ (hsub hnw hn.1 hin)) (retByte he hr1 hi)

end

/-! ## The calls -/

public section

variable [Host] {k : Nat} {c : Call}
  {pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
    LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim}

/-- **A call of `malloc`** of `n > 0` bytes from a leaf `st1` of a drops cut `A` over `OutT`, with
`PEnd` at the leaf: at `B`, the result in ghost `j`, null and `PEnd` as before, or a new block of the
run, aligned, in front of the blocks. -/
theorem mallocT_step (he : Entry c) (hmal : MallocSpec c.rt c.S) (hal : AllocStmt)
    (hnull : AllocNullStmt) {A B : Cut2} (hAc : DropCut A) (hBc : DropCut B)
    {PA PB' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st1 : MachineState} (hA : At2 k c.m0 2008 (OutT c) NoH A PA g st (rtRel (RelC c))) {S : SState}
    (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "malloc" B.i))
    (hrsp : S.reg .rsp = some (.ptr 0 8)) {bl : (Nat → BitVec 64) → List Region}
    (hP : PEnd c pl bl g st1.data) {σ' : List (Nat × Sym)} {j : Nat}
    (hok : callOk2 σ' [(.rax, j)] [] A B 8 S lim0 [cstk] [] = true)
    (hcv : (A.dirty ++ lim0 ++ [cstk]).all (covered σ' (exOf [(.rax, j)] []) A B) = true)
    (hkeep : ∀ i ∈ [17, 30, 31, 35, 36, 37, 38, 39, 43], i ≠ j ∧ ∀ q ∈ σ', q.1 ≠ i)
    (hn : 0 < (reg st1.data .rdi).toNat)
    (hPB : ∀ d : MachineData, d.df = false →
      (∀ p, InRegions (bl g) p → d.dmem.get? p = st1.data.dmem.get? p) →
      (gC σ' [(.rax, j)] [] (A.envAt k g st.data) d j = 0 ∧
          PEnd c pl (fun _ ↦ bl g) (gC σ' [(.rax, j)] [] (A.envAt k g st.data) d) d) ∨
        (gC σ' [(.rax, j)] [] (A.envAt k g st.data) d j ≠ 0 ∧
          MallocAligned (reg st1.data .rdi).toNat (gC σ' [(.rax, j)] [] (A.envAt k g st.data) d j) ∧
          PEnd c pl (fun _ ↦ (gC σ' [(.rax, j)] [] (A.envAt k g st.data) d j,
            (reg st1.data .rdi).toNat) :: bl g) (gC σ' [(.rax, j)] [] (A.envAt k g st.data) d) d) →
      PB' (gC σ' [(.rax, j)] [] (A.envAt k g st.data) d) d) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', At2 k c.m0 2008 (OutT c) NoH B PB' g' st2 (rtRel (RelC c))) st1 := by
  let env := A.envAt k g st.data
  have hk01 := hA.kept.trans (hm.kept_ro hA.wf)
  have hr1 := drop_rsp hAc hA hm hrsp
  obtain ⟨a, lines, pv, σc, sp, pf, haeq, haai, hrun1, hpos, hdisj, hmv, hwh⟩ := hP.run
  have hpre := hrun1.rtPre he hr1
  refine (At2.call hA hm hpc (hmal σc) ⟨hpre, hn, (by call_rule hP.df)⟩ rfl (σ := σ') (res := [(.rax, j)])
    (resM := []) (p := 8) (lim := lim0) (clim := [cstk]) (cp := []) (Rc := RcOfT c env) hok
    fun st2 hq ↦ ?_).mono fun _ h ↦ ⟨_, h⟩
  obtain ⟨⟨σ2, hpost, hres⟩, hdf2⟩ := hq
  set g' := gC σ' [(.rax, j)] [] env st2.data with hg'
  have hg : ∀ i ∈ [17, 30, 31, 35, 36, 37, 38, 39, 43], g' i = g i := fun i hi ↦
    gC_keep (hkeep i hi).2 (fun q hq ↦ by
      rw [List.mem_singleton] at hq; subst hq; exact Ne.symm (hkeep i hi).1) fun q hq ↦ by cases hq
  have hgj : gC σ' [(.rax, j)] [] (A.envAt k g st.data) st2.data j = reg st2.data .rax := by
    simp [gC]
  set L := bl g ++ (a.taken ++ bl2058 g)
  -- What the call keeps: the frame's pieces and the run's blocks.
  have hag : ∀ p, FrameP c p ∨ InRegions L p → st2.data.dmem.get? p = st1.data.dmem.get? p :=
    fun p hp ↦ hrun1.callKeep he hr1 (G := fun _ ↦ False) hpost.2.2.2.1 hp id
  have h58 : bl2058 g' = bl2058 g := bl2058_congrOn fun i hi ↦ hg i (by simp at hi ⊢; omega)
  have hmid : ∀ {L' : List Region}, RunT c lines (L' ++ (a.taken ++ bl2058 g)) sp pf pv σ2 st2.data →
      (∀ b ∈ L' ++ (a.taken ++ bl2058 g), 0 < b.2) →
      (L' ++ (a.taken ++ bl2058 g)).Pairwise (fun x y ↦ Apart x.1 x.2 y.1 y.2) →
      PEnd c pl (fun _ ↦ L') g' st2.data := fun hr hp hd ↦
    PEnd.ofRun he hP hdf2 (fun i hi ↦ hg i (by simp at hi ⊢; omega))
      (midRun_of haeq haai h58 hr hp hd hmv hwh fun p hp ↦ by
        rcases hp with (hp | hp) | ⟨b, hb, hin⟩
        · exact hag p (.inl (frameP_of (by norm_num) (by norm_num) hp))
        · exact hag p (.inl (frameP_of (by norm_num) (by norm_num) hp))
        · exact hag p (.inr ⟨b, List.mem_append_right _ (List.mem_append_left _ hb), hin⟩))
      fun p hp ↦ by
        rcases hp with hp | ⟨b, hb, hin⟩
        · exact hag p (.inl (frameP_of (by norm_num) (by norm_num) hp))
        · exact hag p (.inr ⟨b, List.mem_append_right _ (List.mem_append_right _ hb), hin⟩)
  refine ⟨callEffT he hA hAc.born hAc.entry hrun1 hr1 (List.mem_singleton_self _)
      (Wx := fun _ ↦ False) (fun _ h ↦ h.elim) hpost.1.2 hpost.2.2.2.1 hpost.1.1 _ _,
    fun q hq ↦ (by cases hq), fresh2_none (by rw [hBc.entry.rs]; exact Nat.le_refl _),
    fun q hq ↦ (by rw [hBc.aliases] at hq; cases hq), fun q hq ↦ ?_,
    fun a h ↦ (covered_cov (gC_gok σ' [(.rax, j)] [] env st2.data) hcv (H' := NoH _)
      (fun a h ↦ h) a h).elim .inl fun h ↦ .inr (.inl h),
    hPB st2.data hdf2 (fun p ⟨b, hb, hin⟩ ↦ hag p (.inr ⟨b, List.mem_append_left _ hb, hin⟩)) ?_⟩
  · rw [hBc.bounds, List.mem_singleton] at hq
    subst hq
    exact align0 he (drop_region0 hBc ((hg 17 (by simp)).trans hA.fixed.base_eq) st2.data)
  · rw [hgj]
    rcases hres with ⟨h0, hl⟩ | ⟨hne, hh, hal', hl⟩
    · exact .inl ⟨h0, hmid (hnull he hrun1 hr1 hpost hl) hpos hdisj⟩
    · refine .inr ⟨hne, hal', hmid (hal he hrun1 hr1 hpost hh hl) (fun b hb ↦ ?_)
        (hrun1.pairwise_new hh hn hpos hdisj)⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hn
      · exact hpos b hb

/-- **A call of `memcpy`** from a leaf `st1` of a drops cut `A` over `OutT`, with `PEnd` at the
leaf, the destination in a frame piece off `mu` and `open`'s moved arguments (in the ranges
`clim`) or in one of the blocks `bl g`: at `B`, the ghosts kept, given `PEnd` after the copy, the
bytes copied and the bytes of `mu` and of `bl g` off the destination kept. -/
theorem memcpyT_step (he : Entry c) (hmc : MemcpySpec c.rt c.S) {A B : Cut2} (hAc : DropCut A)
    (hBc : DropCut B) {PA PB' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st1 : MachineState} (hA : At2 k c.m0 2008 (OutT c) NoH A PA g st (rtRel (RelC c))) {S : SState}
    (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memcpy" B.i))
    (hrsp : S.reg .rsp = some (.ptr 0 8)) {bl : (Nat → BitVec 64) → List Region}
    (hP : PEnd c pl bl g st1.data) {clim : List (Nat × Nat × Nat)} (hcl : cstk ∈ clim)
    (hok : callOk2 [] [] [] A B 8 S lim0 clim [] = true)
    (hcv : (A.dirty ++ lim0 ++ clim).all (covered [] (exOf [] []) A B) = true)
    (hpre : MemcpyPre st1.data)
    (hD : ∀ p, InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat p →
      (InLim (A.envAt k g st.data) clim p ∧ FrameP c p ∧ ¬InRange (fa c 1576) 384 p ∧
        ¬InRange (fa c 360) 72 p ∧ ¬InRange (fa c 512) 24 p) ∨ ∃ b ∈ bl g, InRange b.1 b.2 p)
    (hPB : ∀ d : MachineData, d.df = false → PEnd c pl bl g d →
      (∀ i < (reg st1.data .rdx).toNat, d.dmem.get? (reg st1.data .rdi + BitVec.ofNat 64 i) =
        st1.data.dmem.get? (reg st1.data .rsi + BitVec.ofNat 64 i)) →
      (∀ p, (InRange (fa c 1576) 384 p ∨ InRegions (bl g) p) →
        ¬InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat p →
        d.dmem.get? p = st1.data.dmem.get? p) →
      PB' g d) :
    Eventually (step1 Host.exe) (fun st2 ↦ At2 k c.m0 2008 (OutT c) NoH B PB' g st2 (rtRel (RelC c))) st1 := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  let env := A.envAt k g st.data
  have hk01 := hA.kept.trans (hm.kept_ro hA.wf)
  have hr1 := drop_rsp hAc hA hm hrsp
  obtain ⟨a, lines, pv, σc, sp, pf, haeq, haai, hrun1, hpos, hdisj, hmv, hwh⟩ := hP.run
  set L := bl g ++ (a.taken ++ bl2058 g)
  set dst := reg st1.data .rdi
  set n := (reg st1.data .rdx).toNat
  have hrs1 : (rspOf st1.data).toNat = (rspOf c.m0).toNat - 2000 := by
    rw [hr1, NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat]
  -- The destination: none of `mu`'s, `open`'s moved arguments' and the drops' blocks' bytes, and
  -- none of the callee's stack.
  have hav : ∀ p, InRange dst n p → (¬InRange (fa c 1576) 384 p ∧ ¬InRange (fa c 360) 72 p ∧
      ¬InRange (fa c 512) 24 p ∧ ¬InRegions (a.taken ++ bl2058 g) p) ∧ ¬scratch st1.data c.S p ∧
      (scratchRet c.m0 c.n p ∨ ∃ b ∈ L, InRange b.1 b.2 p) := fun p hp ↦ by
    rcases hD p hp with ⟨-, hf, h1576, h360, h512⟩ | ⟨b, hb, hin⟩
    · obtain ⟨hst, hlo, -⟩ := frameP_bytes he hf
      refine ⟨⟨h1576, h360, h512, fun ⟨b, hb, hin⟩ ↦ hrun1.frameOff he hf
        ⟨b, List.mem_append_right _ hb, hin⟩⟩, fun hs ↦ ?_, .inl hst⟩
      rw [ProverX64V3Clmul.KeccakGkr.scratch_iff (by omega)] at hs
      omega
    · have hbL : b ∈ L := List.mem_append_left _ hb
      have hframe : ∀ {o m : Nat}, 16 ≤ o → o + m ≤ 2008 → ¬InRange (fa c o) m p :=
        fun ho hom hf ↦ hrun1.frameOff he (frameP_of ho hom hf) ⟨b, hbL, hin⟩
      refine ⟨⟨hframe (by norm_num) (by norm_num), hframe (by norm_num) (by norm_num),
        hframe (by norm_num) (by norm_num), fun ⟨b', hb', hin'⟩ ↦ hrun1.apartBytes hbL
          (List.mem_append_right _ hb') ((List.pairwise_append.mp hdisj).2.2 b hb b' hb') hin hin'⟩,
        fun hs ↦ he.prov_off ((hrun1.blocks b hbL).2 p hin) (he.scratch_call hr1 hs),
        .inr ⟨b, hbL, hin⟩⟩
  have hdO : ∀ q, InRange dst n q → ¬ σc.own q := fun q hq ho ↦ (hav q hq).2.2.elim
    (fun hs ↦ he.prov_off (hrun1.born (.inl ho)) hs) fun ⟨b, hb, hin⟩ ↦ live_not_own hrun1.frame.2.2.1 (hrun1.blocks b hb).1 hin ho
  refine At2.call hA hm hpc hmc ⟨hpre, (hrun1.rtPre he hr1).1, .of_rt (by call_rule hP.df) (hrun1.rtPre he hr1) hdO⟩ rfl (σ := []) (res := [])
    (resM := []) (p := 8) (lim := lim0) (clim := clim) (cp := []) (Rc := RcOfT c env) hok
    fun st2 hq ↦ ?_
  obtain ⟨hpost, hdf2⟩ := hq
  obtain ⟨hsame, hcopy, hsv, hk⟩ := memcpy_post hpost
  have hs2 : SameOutside st1.data.dmem st2.data.dmem
      (fun p ↦ σc.own p ∨ scratch st1.data c.S p ∨ InRange dst n p ∨
        (st1.data.dmem.get? p).isNone) :=
    hsame.mono fun p hp ↦ hp.elim (fun h ↦ .inr (.inr (.inl h))) fun h ↦ .inr (.inl h)
  have hag : ∀ p, FrameP c p ∨ InRegions L p → ¬InRange dst n p →
      st2.data.dmem.get? p = st1.data.dmem.get? p := fun p hp hnd ↦
    hrun1.callKeep he hr1 hs2 hp hnd
  have hrun2 := hrun1.memcpy he hr1 hpost fun p hp ↦ (hav p hp).2.2
  have hg' : gC [] [] [] env st2.data = g := rfl
  have hPB2 : PEnd c pl bl g st2.data :=
    PEnd.ofRun he hP hdf2 (fun _ _ ↦ rfl)
      (midRun_of haeq haai rfl hrun2 hpos hdisj hmv hwh fun p hp ↦ by
        by_cases hd : InRange dst n p
        · exfalso
          obtain ⟨⟨-, h360, h512, hX⟩, -⟩ := hav p hd
          rcases hp with (hp | hp) | ⟨b, hb, hin⟩
          · exact h512 hp
          · exact h360 hp
          · exact hX ⟨b, List.mem_append_left _ hb, hin⟩
        · rcases hp with (hp | hp) | ⟨b, hb, hin⟩
          · exact hag p (.inl (frameP_of (by norm_num) (by norm_num) hp)) hd
          · exact hag p (.inl (frameP_of (by norm_num) (by norm_num) hp)) hd
          · exact hag p (.inr ⟨b, List.mem_append_right _ (List.mem_append_left _ hb), hin⟩) hd)
      fun p hp ↦ by
        by_cases hd : InRange dst n p
        · exfalso
          obtain ⟨⟨h1576, -, -, hX⟩, -⟩ := hav p hd
          rcases hp with hp | ⟨b, hb, hin⟩
          · exact h1576 hp
          · exact hX ⟨b, List.mem_append_right _ hb, hin⟩
        · rcases hp with hp | ⟨b, hb, hin⟩
          · exact hag p (.inl (frameP_of (by norm_num) (by norm_num) hp)) hd
          · exact hag p (.inr ⟨b, List.mem_append_right _ (List.mem_append_right _ hb), hin⟩) hd
  refine ⟨callEffT he hA hAc.born hAc.entry hrun1 hr1 hcl (Gr := fun _ ↦ False) (Wx := InRange dst n)
      (fun p hp ↦ (hD p hp).elim (fun h ↦ .inl h.1)
        fun ⟨b, hb, hin⟩ ↦ .inr (.inl ⟨b, List.mem_append_left _ hb, hin⟩)) (fun p _ hm ↦ hk p hm) hs2 hsv _ _,
    fun q hq ↦ (by cases hq), fresh2_none (by rw [hBc.entry.rs]; exact Nat.le_refl _),
    fun q hq ↦ (by rw [hBc.aliases] at hq; cases hq), fun q hq ↦ ?_,
    fun a h ↦ (covered_cov (gC_gok [] [] [] env st2.data) hcv (H' := NoH _) (fun a h ↦ h) a
      h).elim .inl fun h ↦ .inr (.inl h), ?_⟩
  · rw [hBc.bounds, List.mem_singleton] at hq
    subst hq
    exact align0 he (drop_region0 hBc (by rw [hg']; exact hA.fixed.base_eq) st2.data)
  · rw [hg']
    refine hPB st2.data hdf2 hPB2 (fun i hi ↦ hcopy i hi (hav _ (inRange_of_lt _ hi)).2.1
      (hpre.2.2.1 i hi)) fun p hp hnd ↦ ?_
    rcases hp with hp | ⟨b, hb, hin⟩
    · exact hag p (.inl (frameP_of (by norm_num) (by norm_num) hp)) hnd
    · exact hag p (.inr ⟨b, List.mem_append_left _ hb, hin⟩) hnd

end

/-! ## The steps -/

public section

variable [Host] {k : Nat} {c : Call}
  {pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
    LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim}

omit [Host] in
theorem dropCut_1727 : DropCut c1727 := ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩
omit [Host] in
theorem dropCut_1735 : DropCut c1735 := ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩
omit [Host] in
theorem dropCut_1742 : DropCut c1742 := ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩
omit [Host] in
theorem dropCut_1748 : DropCut c1748 := ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩
omit [Host] in
theorem dropCut_1757 : DropCut c1757 := ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩
omit [Host] in
theorem dropCut_1765 : DropCut c1765 := ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩

omit [Host] in
/-- The region-0 write sets of the clone's walks. -/
theorem lim16 : ∀ q ∈ ([(0, 8, 16)] : List (Nat × Nat × Nat)),
    q.1 = 0 ∧ (q.2.2 ≤ 360 ∨ 536 ≤ q.2.1) ∧ q.2.2 ≤ 1576 := by decide

/-- The test of a ghost against zero (`test %r, %r`). -/
theorem var_zero {env : Env} {j : Nat} :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)).eval env =
      decide (env.vars j = 0) := by
  rw [zero_cond (x := .var j) (a := (env.vars j).toNat)
    (by show env.vars j = _; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]) (env.vars j).isLt]
  simp only [decide_eq_decide]
  exact ⟨fun h ↦ BitVec.eq_of_toNat_eq h, fun h ↦ by rw [h]; rfl⟩

omit [Host] in
/-- **A slice copied** from `src` to the block or piece at `dst`, `memcpy`'s bytes. -/
theorem slice_copy {d d' : DataMem} {src dst : BitVec 64} {xs : List LeanVM.Parameters.E}
    (h : SliceAt 24 8 (F192At (fun _ ↦ True)) d src.toNat xs) (hne : dst ≠ 0)
    (hal : dst.toNat % 8 = 0) (hnw : dst.toNat + 24 * xs.length ≤ 2 ^ 64)
    (hag : ∀ i < 24 * xs.length, d'.get? (dst + BitVec.ofNat 64 i) = d.get? (src + BitVec.ofNat 64 i)) :
    SliceAt 24 8 (F192At (fun _ ↦ True)) d' dst.toNat xs :=
  ⟨fun h0 ↦ hne (BitVec.eq_of_toNat_eq h0), hal, elemsE_copy h.2.2 hnw fun i hi ↦ by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact hag i hi⟩

/-- **From `c1727`**: the point's `malloc(24 L)`, at `c1735`. -/
theorem s1727 (hp : Placed WitnessProve.code k) (he : Entry c) (hmal : MallocSpec c.rt c.S)
    (hal : AllocStmt) (hnull : AllocNullStmt) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (OutT c) NoH c1727 (P1727 c pl) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (Back k c (OutT c) st "malloc" c1735 (P1735 c pl)) st := by
  obtain ⟨hpb, hval⟩ := hA.p
  have hb := ptLen_bounds he
  let env := c1727.envAt k g st.data
  have hx : ptLenS.eval env = BitVec.ofNat 64 (ptLen c) :=
    ptLenS_eval hpb.g37 hpb.g31 (by have := he.shape.nLog_ge; omega)
  refine walkReach hp hA w1727 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ _ ↦ ?_, fun st1 ⟨hm, _, hpc⟩ hrs ↦ ?_, trivial⟩
  · -- the empty point's branch
    have h0 : (SBool.cmp .eq .W64 (.bin .and .W64 ptLenS ptLenS) (.lit 0)).eval env = true := hc.1
    rw [zero_cond hx (by omega)] at h0
    simp only [decide_eq_true_eq] at h0
    omega
  obtain ⟨r1, -, -⟩ := w1727_ok
  obtain ⟨hrdi, hr15⟩ := w1727_rdi
  have hb0 := drop_region0 (k := k) dropCut_1727 hA.fixed.base_eq st.data
  obtain ⟨hP1, -⟩ := PEnd.walkLeaf he hb0 hpb lim16 (hm.kept_ro hA.wf)
    (hm.sameOutside_within hA.wf w1727_ww) hm.df
  have h24 : (times24 ptLenS).eval env = BitVec.ofNat 64 (24 * ptLen c) := times24_eval hx
  have hrdi1 : (reg st1.data .rdi).toNat = 24 * ptLen c := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi, h24, toNat_ofNat_lt (by omega)]
  refine back_of hrs hpc (rsp_call hA rfl hm r1) rfl rfl rfl (mallocT_step he hmal hal hnull dropCut_1727 dropCut_1735 hA hm hpc r1 hP1 e1735 e1735_cov
    (by decide) (by rw [hrdi1]; omega) fun d hdf _ hres ↦ ?_)
  set g' := gC [(104, regOf w1727.S1 .r15)] [(.rax, 71)] [] env d
  have hk : ∀ i ∈ [96, 97, 98], g' i = g i := fun i hi ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> exact gC_keep (by simp) (by simp) (by simp)
  refine ⟨?_, ?_, ?_⟩
  · show (sv [(104, regOf w1727.S1 .r15)] 104).eval env = _
    simp only [sv, List.lookup, beq_self_eq_true, Option.getD_some, regOf, hr15]
    exact h24
  · obtain ⟨v1, v2, v3⟩ := hval
    exact ⟨by rw [hk 96 (by simp)]; exact v1, by rw [hk 97 (by simp)]; exact v2,
      by rw [hk 98 (by simp)]; exact v3⟩
  · rcases hres with ⟨h0, h⟩ | ⟨hne, hal', h⟩
    · exact .inl ⟨h0, h⟩
    · refine .inr ⟨hne, by simpa using hal' 3 (by decide) (by rw [hrdi1]; omega),
        h.congrBl (by rw [hrdi1]; rfl)⟩

/-- **From `c1735`**: a null copy stops; otherwise the point's `memcpy`, at `c1742`. -/
theorem s1735 (hp : Placed WitnessProve.code k) (he : Entry c) (hmc : MemcpySpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (OutT c) NoH c1735 (P1735 c pl) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ (reg st.data .rax = 0 ∧ RefusedExit st') ∨
      ∃ g', At2 k c.m0 2008 (OutT c) NoH c1742 (P1742 c pl) g' st' (rtRel (RelC c))) st := by
  obtain ⟨h104, hval, hres⟩ := hA.p
  have hb := ptLen_bounds he
  obtain ⟨r0, r1, rdi, rsi, rdx, -⟩ := w1735_ok
  refine At2.walk hp hA w1735 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ null_leaf hp (at2_ofT hA rfl) rfl hm r0 w1735_rdi (by decide) hpc rfl hc.1 (fun h0 ↦ hres.elim (·.2.1) fun h ↦ absurd h0 h.1),
      fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  let env := c1735.envAt k g st.data
  have hne : g 71 ≠ 0 := by
    have h0 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 71) (.var 71)) (.lit 0)).eval env =
      false := hc.1
    rw [var_zero] at h0
    have h0' : ¬env.vars 71 = 0 := by simpa using h0
    exact h0'
  obtain ⟨-, hal71, hpb⟩ : g 71 ≠ 0 ∧ (g 71).toNat % 8 = 0 ∧ PEnd c pl (ptBl71 c) g st.data := by
    rcases hres with ⟨h0, -⟩ | h
    · exact absurd h0 hne
    · exact h
  have hb0 := drop_region0 (k := k) dropCut_1735 hA.fixed.base_eq st.data
  obtain ⟨hP1, -⟩ := PEnd.walkLeaf he hb0 hpb lim16 (hm.kept_ro hA.wf)
    (hm.sameOutside_within hA.wf w1735_ww) hm.df
  have hr1 := drop_rsp dropCut_1735 hA hm r1
  have hdi : reg st1.data .rdi = g 71 := hm.regs .rdi _ rdi
  have hsi : reg st1.data .rsi = g 38 := hm.regs .rsi _ rsi
  have hn : (reg st1.data .rdx).toNat = 24 * ptLen c := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ rdx]
    show (g 104).toNat = _
    rw [h104, toNat_ofNat_lt (by omega)]
  obtain ⟨a, lines, pv, σc, sp, pf, -, -, hrun1, -, hdisj, -, -⟩ := hP1.run
  have hb71 : (g 71, 24 * ptLen c) ∈ ptBl71 c g ++ (a.taken ++ bl2058 g) := List.mem_cons_self
  have hb38 : (g 38, 24 * ptLen c) ∈ a.taken ++ bl2058 g :=
    List.mem_append_right _ (pt_mem he hP1.pointLen.2)
  have hpre : MemcpyPre st1.data :=
    memcpyPre_blocks he hrun1 hr1 (hrun1.rtPre he hr1).1 hb71 (List.mem_cons_of_mem _ hb38)
      ((List.pairwise_cons.mp hdisj).1 _ hb38) hdi hsi (by rw [hn]; omega) (by rw [hn]; omega)
  have hnw := (hrun1.frame.2.2.1.2.2 _ (hrun1.blocks _ hb71).1).2.1
  refine (memcpyT_step he hmc dropCut_1735 dropCut_1742 hA hm hpc r1 hP1
    (List.mem_singleton_self _) e1742 e1742_cov hpre (fun p hp ↦ .inr ⟨_, List.mem_cons_self,
      by rw [hdi, hn] at hp; exact hp⟩) fun d hdf hpb2 hcopy _ ↦ ?_).mono fun _ h ↦ .inr ⟨_, h⟩
  refine ⟨hpb2, hval, ⟨hne, hal71⟩, slice_copy (src := g 38) hP1.point hne hal71
    (by rw [hP1.pointLen.1]; exact hnw) fun i hi ↦ ?_⟩
  rw [hP1.pointLen.1] at hi
  rw [← hdi, ← hsi]
  exact hcopy i (by rw [hn]; exact hi)

/-- **From `c1742`**: the weights' `malloc(38400)`, at `c1748`. -/
theorem s1742 (hp : Placed WitnessProve.code k) (he : Entry c) (hmal : MallocSpec c.rt c.S)
    (hal : AllocStmt) (hnull : AllocNullStmt) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (OutT c) NoH c1742 (P1742 c pl) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (Back k c (OutT c) st "malloc" c1748 (P1748 c pl)) st := by
  obtain ⟨hpb, hval, hne71, hpt⟩ := hA.p
  have hb := ptLen_bounds he
  refine walkReach hp hA w1742 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ hrs ↦ ?_, trivial⟩
  let env := c1742.envAt k g st.data
  obtain ⟨r1, rdi, -⟩ := w1742_ok
  have hb0 := drop_region0 (k := k) dropCut_1742 hA.fixed.base_eq st.data
  obtain ⟨hP1, hag1⟩ := PEnd.walkLeaf he hb0 hpb lim16 (hm.kept_ro hA.wf)
    (hm.sameOutside_within hA.wf w1742_ww) hm.df
  have hrdi1 : (reg st1.data .rdi).toNat = 38400 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ rdi]; rfl
  refine back_of hrs hpc (rsp_call hA rfl hm r1) rfl rfl rfl (mallocT_step he hmal hal hnull dropCut_1742 dropCut_1748 hA hm hpc r1 hP1 e1748 e1748_cov
    (by decide) (by rw [hrdi1]; omega) fun d hdf hagd hres ↦ ?_)
  set g' := gC [] [(.rax, 73)] [] env d
  have hk : ∀ i ∈ [71, 96, 97, 98], g' i = g i := fun i hi ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> exact gC_keep (by simp) (by simp) (by simp)
  have h71 := hk 71 (by simp)
  obtain ⟨v1, v2, v3⟩ := hval
  refine ⟨⟨by rw [hk 96 (by simp)]; exact v1, by rw [hk 97 (by simp)]; exact v2,
      by rw [hk 98 (by simp)]; exact v3⟩, by rw [h71]; exact hne71, ?_, ?_⟩
  · rw [h71]
    refine sliceE_agree hpt fun i hi ↦ (hagd _ ⟨_, List.mem_singleton_self _,
      slice_inRange (b := (g 71, 24 * ptLen c)) (by rw [pointM_length he]) hi⟩).trans
      (hag1 _ ⟨_, List.mem_singleton_self _,
        slice_inRange (b := (g 71, 24 * ptLen c)) (by rw [pointM_length he]) hi⟩)
  · rcases hres with ⟨h0, h⟩ | ⟨hne, hal', h⟩
    · exact .inl ⟨h0, h.congrBl (by simp [ptBl71, h71])⟩
    · refine .inr ⟨hne, by simpa using hal' 3 (by decide) (by rw [hrdi1]; omega),
        h.congrBl (by simp [firstBl, ptBl71, h71, hrdi1])⟩

/-- **From `c1748`**: a null copy stops; otherwise the weights' `memcpy`, at `c1757`. -/
theorem s1748 (hp : Placed WitnessProve.code k) (he : Entry c) (hmc : MemcpySpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (OutT c) NoH c1748 (P1748 c pl) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ (reg st.data .rax = 0 ∧ RefusedExit st') ∨
      ∃ g', At2 k c.m0 2008 (OutT c) NoH c1757 (P1757 c pl) g' st' (rtRel (RelC c))) st := by
  obtain ⟨hval, hne71, hpt, hres⟩ := hA.p
  have hb := ptLen_bounds he
  obtain ⟨r0, r1, rdi, rsi, rdx, -⟩ := w1748_ok
  refine At2.walk hp hA w1748 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ null_leaf hp (at2_ofT hA rfl) rfl hm r0 w1748_rdi (by decide) hpc rfl hc.1 (fun h0 ↦ hres.elim (·.2.1) fun h ↦ absurd h0 h.1),
      fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  let env := c1748.envAt k g st.data
  have hne : g 73 ≠ 0 := by
    have h0 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 73) (.var 73)) (.lit 0)).eval env =
      false := hc.1
    rw [var_zero] at h0
    have h0' : ¬env.vars 73 = 0 := by simpa using h0
    exact h0'
  obtain ⟨-, hal73, hpb⟩ : g 73 ≠ 0 ∧ (g 73).toNat % 8 = 0 ∧ PEnd c pl (firstBl c) g st.data := by
    rcases hres with ⟨h0, -⟩ | h
    · exact absurd h0 hne
    · exact h
  have hb0 := drop_region0 (k := k) dropCut_1748 hA.fixed.base_eq st.data
  obtain ⟨hP1, hag1⟩ := PEnd.walkLeaf he hb0 hpb lim16 (hm.kept_ro hA.wf)
    (hm.sameOutside_within hA.wf w1748_ww) hm.df
  have hr1 := drop_rsp dropCut_1748 hA hm r1
  have hdi : reg st1.data .rdi = g 73 := hm.regs .rdi _ rdi
  have hsi : reg st1.data .rsi = g 43 := hm.regs .rsi _ rsi
  have hn : (reg st1.data .rdx).toNat = 38400 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ rdx]; rfl
  obtain ⟨a, lines, pv, σc, sp, pf, -, -, hrun1, -, hdisj, -, -⟩ := hP1.run
  have hb73 : (g 73, 38400) ∈ firstBl c g ++ (a.taken ++ bl2058 g) := List.mem_cons_self
  have hb71 : (g 71, 24 * ptLen c) ∈ firstBl c g ++ (a.taken ++ bl2058 g) :=
    List.mem_cons_of_mem _ List.mem_cons_self
  have hb43 : (g 43, 38400) ∈ (g 71, 24 * ptLen c) :: (a.taken ++ bl2058 g) :=
    List.mem_cons_of_mem _ (List.mem_append_right _ clone_mem)
  have hap := (List.pairwise_cons.mp hdisj).1
  have hpre : MemcpyPre st1.data :=
    memcpyPre_blocks he hrun1 hr1 (hrun1.rtPre he hr1).1 hb73 (List.mem_cons_of_mem _ hb43)
      (hap _ hb43) hdi hsi (by rw [hn]; omega) (by rw [hn]; omega)
  have hnw := (hrun1.frame.2.2.1.2.2 _ (hrun1.blocks _ hb73).1).2.1
  refine (memcpyT_step he hmc dropCut_1748 dropCut_1757 hA hm hpc r1 hP1
    (List.mem_singleton_self _) e1757 e1757_cov hpre (fun p hp ↦ .inr ⟨_, List.mem_cons_self,
      by rw [hdi, hn] at hp; exact hp⟩) fun d hdf hpb2 hcopy hagd ↦ ?_).mono
    fun _ h ↦ .inr ⟨_, h⟩
  have hin71 : ∀ i < 24 * (pointM c).length,
      InRange (g 71) (24 * ptLen c) (BitVec.ofNat 64 (g 71).toNat + BitVec.ofNat 64 i) :=
    fun i hi ↦ slice_inRange (b := (g 71, 24 * ptLen c)) (by rw [pointM_length he]) hi
  refine ⟨hpb2, hval, hne71, ⟨hne, hal73⟩,
    sliceE_agree hpt fun i hi ↦ (hagd _ (.inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
      hin71 i hi⟩) fun hd ↦ hrun1.apartBytes hb73 hb71 (hap _ List.mem_cons_self)
        (by rw [hdi, hn] at hd; exact hd) (hin71 i hi)).trans
      (hag1 _ ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hin71 i hi⟩),
    slice_copy (src := g 43) hP1.clone hne hal73 (by rw [hP1.weightsLen]; exact hnw)
      fun i hi ↦ ?_⟩
  rw [hP1.weightsLen] at hi
  rw [← hdi, ← hsi]
  exact hcopy i (by rw [hn]; exact hi)

/-- **From `c1757`**: the value moved (the walk's stores) and `mu`'s `memcpy` through RBP, at
`c1765`. -/
theorem s1757 (hp : Placed WitnessProve.code k) (he : Entry c) (hmc : MemcpySpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (OutT c) NoH c1757 (P1757 c pl) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe)
      (fun st' ↦ ∃ g', At2 k c.m0 2008 (OutT c) NoH c1765 (P1765 c pl) g' st' (rtRel (RelC c))) st := by
  obtain ⟨h1, h2, h3, h4, hn', hS⟩ := he.rsp_toNat
  have hbase : c.base.toNat + 2016 ≤ 2 ^ 64 := by omega
  obtain ⟨hpb, hval, hne71, hne73, hpt, hwc⟩ := hA.p
  refine At2.walk hp hA w1757 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨r1, rdi, rsi, rdx, ww⟩ := w1757_ok
  have hb0 := drop_region0 (k := k) dropCut_1757 hA.fixed.base_eq st.data
  obtain ⟨hP1, hag1⟩ := PEnd.walkLeaf he hb0 hpb (lim := [(0, 8, 16), (0, 1096, 1120)])
    (by decide) (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf ww) hm.df
  have hk01 := hA.kept.trans (hm.kept_ro hA.wf)
  have hr1 := drop_rsp dropCut_1757 hA hm r1
  have hdi : reg st1.data .rdi = fa c 1120 := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ rdi]; exact eval_ptr hb0 1120
  have hsi : reg st1.data .rsi = fa c 1576 := by
    show st1.data.regs.get64 .rsi = _
    rw [hm.regs .rsi _ rsi]; exact eval_ptr hb0 1576
  have hn : (reg st1.data .rdx).toNat = 384 := by
    show (st1.data.regs.get64 .rdx).toNat = _
    rw [hm.regs .rdx _ rdx]; rfl
  have hrsp8 : rspOf st1.data = fa c 8 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ r1]; exact eval_ptr hb0 8
  have hnw : ∀ o, o ≤ 2008 → (fa c o).toNat = c.base.toNat + o := fun o ho ↦
    toNat_add_ofNat _ _ (by omega)
  obtain ⟨a, lines, pv, σc, sp, pf, -, -, hrun1, -, -, -, -⟩ := hP1.run
  have hpre : MemcpyPre st1.data := by
    refine memcpyPre_mk (hrun1.rtPre he hr1).1 ?_ ?_ ?_ ?_ (by rw [hn]; omega) ?_ ?_
    · rw [hdi, hn]; exact fa_mapped he hk01 (by norm_num)
    · rw [hsi, hn]; exact fa_mapped he hk01 (by norm_num)
    · rw [hdi, hn]; unfold NoWrap; rw [hnw _ (by norm_num)]; omega
    · rw [hsi, hn]; unfold NoWrap; rw [hnw _ (by norm_num)]; omega
    · intro i hi hin
      rw [hdi, hsi, hn] at *
      exact ProverX64V3Clmul.Runtime.not_inRange_of_apart
        (fa_apart hbase (o1 := 1120) (n1 := 384) (o2 := 1576) (n2 := 384) (by norm_num)
          (by norm_num)) (by unfold NoWrap; rw [hnw _ (by norm_num)]; omega)
        (by unfold NoWrap; rw [hnw _ (by norm_num)]; omega) (inRange_of_lt _ hi) hin
    · intro i hi hin
      rw [hdi, hn, hrsp8] at *
      exact ProverX64V3Clmul.Runtime.not_inRange_of_apart
        (apart_symm (fa_apart hbase (o1 := 8) (n1 := 8) (o2 := 1120) (n2 := 384) (by norm_num)
          (by norm_num))) (by unfold NoWrap; rw [hnw _ (by norm_num)]; omega)
        (by unfold NoWrap; rw [hnw _ (by norm_num)]; omega) (inRange_of_lt _ hi) hin
  -- The destination, `[1120, 1504)` of region `0`, misses `mu` and `open`'s moved arguments.
  have hfa : ∀ {o m : Nat}, o + m ≤ 2008 → (1504 ≤ o ∨ o + m ≤ 1120) → ∀ {p},
      InRange (fa c 1120) 384 p → ¬InRange (fa c o) m p := fun {o m} hom ho p hp hp' ↦ by
    rcases ho with ho | ho
    · exact ProverX64V3Clmul.Runtime.not_inRange_of_apart
        (fa_apart hbase (o1 := 1120) (n1 := 384) (by omega) hom)
        (by unfold NoWrap; rw [hnw _ (by norm_num)]; omega)
        (by unfold NoWrap; rw [hnw _ (by omega)]; omega) hp' hp
    · exact ProverX64V3Clmul.Runtime.not_inRange_of_apart
        (fa_apart hbase (n1 := m) (o2 := 1120) (n2 := 384) ho (by norm_num))
        (by unfold NoWrap; rw [hnw _ (by omega)]; omega)
        (by unfold NoWrap; rw [hnw _ (by norm_num)]; omega) hp hp'
  refine (memcpyT_step he hmc dropCut_1757 dropCut_1765 hA hm hpc r1 hP1
    (clim := [cstk, (0, 1120, 1504)]) List.mem_cons_self e1765 e1765_cov hpre
    (fun p hp ↦ by
      rw [hdi, hn] at hp
      exact .inl ⟨inLim_of_fa he hb0 (by norm_num) (by simp) hp,
        frameP_of (by norm_num) (by norm_num) hp, hfa (by norm_num) (.inl (by norm_num)) hp,
        hfa (by norm_num) (.inr (by norm_num)) hp, hfa (by norm_num) (.inr (by norm_num)) hp⟩)
    fun d hdf hpb2 hcopy hagd ↦ ?_).mono fun _ h ↦ ⟨_, h⟩
  have hblk : ∀ {b : Region}, b ∈ firstBl c g → ∀ p, InRange b.1 b.2 p →
      d.dmem.get? p = st.data.dmem.get? p := fun hb p hin ↦
    (hagd p (.inr ⟨_, hb, hin⟩) fun hd ↦ by
      rw [hdi, hn] at hd
      exact hrun1.frameOff he (frameP_of (by norm_num) (by norm_num) hd)
        ⟨_, List.mem_append_left _ hb, hin⟩).trans (hag1 p ⟨_, hb, hin⟩)
  have hmu := hP1.mu
  refine ⟨hpb2, hval, hne71, hne73,
    sliceE_agree hpt fun i hi ↦ hblk (List.mem_cons_of_mem _ List.mem_cons_self) _
      (slice_inRange (b := (g 71, 24 * ptLen c)) (by rw [pointM_length he]) hi),
    sliceE_agree hwc fun i hi ↦ hblk List.mem_cons_self _
      (slice_inRange (b := (g 73, 38400)) (by rw [hP1.weightsLen]) hi),
    ⟨?_, ?_, elemsE_copy hmu.2.2 ?_ fun i hi ↦ ?_⟩⟩
  · rw [fr, hnw _ (by norm_num)]; omega
  · have := he.rsp16
    rw [fr, hnw _ (by norm_num)]; omega
  · rw [fr, hnw _ (by norm_num), firstM_mu_length he]; omega
  · rw [firstM_mu_length he] at hi
    rw [fr, fr, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have := hcopy i (by rw [hn]; exact hi)
    rw [hdi, hsi] at this
    exact this

end

/-! ## `S3Stmt` -/

public section

/-- **(S3) From `c1727` to `c1765`**: the first claim cloned, or a stop. -/
theorem s3_step [Host] : S3Stmt := by
  intro k c pl g st hp he hmal hmc hal hnull hA
  exact andThen (back_then ret1735 (s1727 hp he hmal hal hnull hA) fun _ _ h ↦ s1735 hp he hmc h) fun _ ⟨_, h⟩ ↦
      andThen (back_then ret1748 (s1742 hp he hmal hal hnull h) fun _ _ h ↦ s1748 hp he hmc h) fun _ ⟨_, h⟩ ↦
          (s1757 hp he hmc h).mono fun _ h ↦ .inr h

end

#guard_axioms s3_step

end ProverX64V3Clmul.KeccakGkr.Prove
