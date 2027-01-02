module

public import ProverAsm.Whir.Rec.Zero.JobBody
public import ProverAsm.Whir.Rec.Zero.JobWalks
public import ProverAsm.Whir.Rec.Zero.Sites
public import ProverAsm.Whir.Rec.Zero.RingsMem
public import ProverAsm.Whir.Rec.Zero.Sizes
import all ProverAsm.Whir.Rec.Zero.JobWalks
public import ProverX64V3Clmul.Whir.LiftPatterns.Contract
public import Bridge.ProverX64V3Clmul.Code.Whir.BasisTermsClosure03
public meta import ProverAsm.Whir.Rec.Zero.Sites
public meta import ProverX64V3Clmul.Whir.LiftPatterns.Contract
import ProverX64V3Clmul.Whir.LiftPatterns.Run
import ProverAsm.Whir.Rec.Weights.GlueMem
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# The weights of the patterns (x86-64)

`patterns_job`: from the job's layout (directive 1397, `AtPatterns`) each run comes to directive 1533 (`AtWeights`): the buffer holds the patterns' weights on each block.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Whir.Open (itAt Lead gotRun_of)
open ProverX64V3Clmul.Whir.Chunks (ChunkJob shuffle)
open ProverX64V3Clmul.Whir.FnDisp (tasks)
open ProverX64V3Clmul.Whir.LiftPatterns (LiftPatternsAt LiftShape liftPatternsJob liftPatternsLabel liftPatterns_ok liftPatterns_run claims)
open ProverAsm.Commit.X64.Keep (add_nat ult_nat eq_nat)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option linter.unusedSectionVars false

@[expose] public section

/-- **Where the job finds its data**: the `Terms` are in the frame; `ap` is the last row of `A`, `b` the output. -/
def at55 (m0 : MachineData) (d : DataMem) (ap b : BitVec 64) : LiftPatternsAt :=
  ⟨⟨fr m0 288, fr m0 400, fr m0 752, fr m0 3136, b⟩, fr m0 960, fr m0 1192, ap, pw d (fr m0 1192), pw d (off (fr m0 1192) 48), fun i ↦ pw d (off (off (pw d (off (fr m0 1192) 48)) (120 * i)) 24)⟩

/-- The read-only data that it reads. -/
def ro55 [Kraken.Labels] : List (BitVec 64 × Nat) := [(addrOf ".LCPI667_0", 16)]

/-- The words of the frame that it reads besides the chain. -/
def fr55 : List (Nat × Nat) := [(752, 8), (960, 24), (1192, 136)]

end

public section

theorem tab55 : (".LCPI667_0", shuffle) ∈ recTables := by heavy_decide
theorem vt55 : (site55.vt, liftPatternsLabel) ∈ whirVtables := by heavy_decide

/-- `1` at the least, as the walks have it: two threads are there. -/
theorem two_threads {perf eff T : Nat} (hT : T = perf + eff) (h56 : T < 2 ^ 56) (h : (CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 eff) (BitVec.ofNat 64 perf)) (BitVec.ofNat 64 1) ||
    CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 eff) (BitVec.ofNat 64 perf)) (BitVec.ofNat 64 1)) = false) : 2 ≤ T := by
  rw [add_nat, ult_nat (by omega) (by decide), eq_nat (by omega) (by decide), Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not] at h
  omega

/-- The elements of a `Vec<F192>`, as one run of bytes. -/
theorem vecOf_es {d : DataMem} {x p : BitVec 64} {xs : List E} (h : VecOfAt d x p 24 8 (EAt d) xs) : EsAt d p xs := by
  obtain ⟨-, -, -, -, -, h6, h7⟩ := h
  refine es_of h6 fun j hj i hi ↦ ?_
  have := h7 j hj i (by rw [NativeProver.Transcript.length_toBytes]; exact hi)
  rw [off_off'] at this
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, this, List.getElem?_eq_getElem (by rw [NativeProver.Transcript.length_toBytes]; exact hi), Option.getD_some]
where
  off_off' {p : BitVec 64} {i j : Nat} : off p i + BitVec.ofNat 64 j = p + BitVec.ofNat 64 (i + j) := by rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The address of `IN_TASK` in the walks around a job. -/
theorem ptr20 [Host] (m0 : MachineData) (tb : BitVec 64) (perf eff : Nat) (x : Nat → BitVec 64) (d : MachineData) {A : Cut2} (k : Nat := 0) (hA : A.rs = [(17, recFrame + 16 + 8), (30, 20), (31, 1)] := by rfl) :
    (Sym.ptr 2 0).eval (A.envAt k (gZ m0 tb perf eff x) d) = itAt tb := by
  show (((A.regions (gZ m0 tb perf eff x))[2]?).map (·.1)).getD 0 + BitVec.ofInt 64 0 = _
  rw [show A.regions (gZ m0 tb perf eff x) = A.rs.map (fun r ↦ (gZ m0 tb perf eff x r.1, r.2)) from rfl, hA, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  rfl

/-- A part of a range. -/
theorem part_range {p q : BitVec 64} {N o n : Nat} (h : o + n ≤ N) (hq : InRange (p + BitVec.ofNat 64 o) n q) : InRange p N q := by
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_lt' (by omega)

theorem word_off {d : DataMem} {x : BitVec 64} {o v : Nat} (h : UsizeAt d (off x o) v) : WordAt d (x + BitVec.ofNat 64 o) 8 v := ProverAsm.Bus.X64.wordAt_of_usizeAt h

/-- The words of the claims of the pattern at `o`. -/
theorem claim_words {d : DataMem} {pp : BitVec 64} {o v w : Nat} (h2 : UsizeAt d (off (off (off pp o) 24) 8) v) (h3 : UsizeAt d (off (off (off pp o) 24) 16) w) :
    WordAt d (pp + BitVec.ofNat 64 (o + 32)) 8 v ∧ WordAt d (pp + BitVec.ofNat 64 (o + 32) + 8#64) 8 w := by
  rw [off_off, off_off, show o + 24 + 8 = o + 32 by omega] at h2
  rw [off_off, off_off, show o + 24 + 16 = o + 32 + 8 by omega] at h3
  refine ⟨word_off h2, ?_⟩
  have := word_off h3
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

theorem claims_get {T : ProverAsm.Model.Whir.StackOpen.Terms} {i : Nat} (hi : i < T.patterns.length) : claims T i = (T.patterns[i]).claims := by
  rw [claims, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

/-- **The patterns' claims**, from the terms. -/
theorem claims_src {own : List (BitVec 64 × Nat)} {d : DataMem} {x : BitVec 64} {T : ProverAsm.Model.Whir.StackOpen.Terms} (hT : TermsH own d x T) {i : Nat} (hi : i < T.patterns.length) :
    WordAt d (pw d (off x 48) + BitVec.ofNat 64 (120 * i + 32)) 8 (pw d (off (off (pw d (off x 48)) (120 * i)) 24)).toNat ∧ WordAt d (pw d (off x 48) + BitVec.ofNat 64 (120 * i + 32) + 8#64) 8 (claims T i).length ∧
      NoWrap (pw d (off (off (pw d (off x 48)) (120 * i)) 24)) (8 * (claims T i).length) ∧ ∀ q < (claims T i).length, WordAt d (pw d (off (off (pw d (off x 48)) (120 * i)) 24) + BitVec.ofNat 64 (8 * q)) 8 ((claims T i).getD q 0) := by
  obtain ⟨⟨-, -, -, -, -, -, p7⟩, -⟩ := id hT.pats
  obtain ⟨⟨⟨-, c2, c3, -, -, c6, c7⟩, -⟩, -⟩ := p7 i hi
  rw [claims_get hi]
  obtain ⟨w1, w2⟩ := claim_words c2 c3
  refine ⟨w1, w2, c6, fun q hq ↦ ?_⟩
  have := c7 q hq
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]
  exact word_off this

/-- **The words of the terms.** -/
theorem terms_src {own : List (BitVec 64 × Nat)} {d : DataMem} {x : BitVec 64} {T : ProverAsm.Model.Whir.StackOpen.Terms} (hT : TermsH own d x T) :
    WordAt d (x + 8#64) 8 (pw d x).toNat ∧ WordAt d (x + 16#64) 8 T.gamma.size ∧ WordAt d (x + 56#64) 8 (pw d (off x 48)).toNat ∧ WordAt d (x + 64#64) 8 T.patterns.length ∧ WordAt d (x + 120#64) 8 T.laneVars ∧ WordAt d (x + 128#64) 8 T.lowVars := by
  obtain ⟨⟨-, g2, g3, -⟩, -⟩ := id hT.gamma
  obtain ⟨⟨-, p2, p3, -⟩, -⟩ := id hT.pats
  rw [off_off] at p2 p3
  rw [Array.length_toList] at g3
  exact ⟨word_off g2, word_off g3, word_off p2, word_off p3, word_off hT.lane, word_off hT.low⟩

section
variable [Host] {rt : Runtime} {S Sd : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 m : MachineData} {lines : Nat → BitVec 64 × Nat} {pb : PsBufs} {sp : Sponge} {threads : Nat} {own : List (BitVec 64 × Nat)} {ap : BitVec 64}

theorem terms_map (H : Home rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0) (hS : recFrame + 8 ≤ S) (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines own m) {i : Nat} (hi : i < 136) :
    (m.dmem.get? (fr m0 1192 + BitVec.ofNat 64 i)).isSome := by
  have hr := H.rsp
  have hrf : recFrame = 7816 := rfl
  have e1 := H.sub (n := recFrame) (by omega)
  have e : fr m0 1192 + BitVec.ofNat 64 i = slot m0 recFrame (1192 + i) := by
    rw [show fr m0 1192 = slot m0 recFrame 1192 from rfl]; unfold slot; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e]
  refine hk.stk_map H (H.stkR.mpr ?_)
  unfold slot
  rw [toNat_add_ofNat _ _ (by omega), e1]
  omega

theorem lift_shape (hsh : TermsShape a.μ a.B.terms) (Z : ZeroSizes a threads) : LiftShape a.B.terms (lastRow a threads).toList.length := by
  refine ⟨by rw [hsh.low, Z.terms.1]; exact Z.mu.1, by rw [Z.terms.1]; have := Z.mu.2.1; omega, fun i hi c hc ↦ ?_⟩
  rw [claims_get hi] at hc
  have h1 := (hsh.pat _ (List.getElem_mem hi)).2.2 c hc
  refine ⟨?_, by rw [hsh.gamma]; exact Nat.mul_le_mul_right _ h1⟩
  rw [Array.length_toList, Z.row]
  show c < a.B.terms.ranges.length + _
  omega

/-- **What the job reads**, at the cut. -/
theorem patterns_src (H : Home rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0) (hS : recFrame + 8 ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines own m) (hsh : TermsShape a.μ a.B.terms) (Z : ZeroSizes a threads)
    (h : AtPatterns rt S σ T pool wp tb cell sc a m0 σ' lines pb sp threads m) (hT : TermsH (stayBlocks a m0.dmem) m.dmem (fr m0 1192) a.B.terms)
    (hrowE : EsAt m.dmem ap (lastRow a threads).toList) (hapN : ap.toNat = wordOf m.dmem (fr m0 1336) 8) : (liftPatternsJob (at55 m0 m.dmem ap (reg m .rbp)) a.B.terms (lastRow a threads).toList).Src m.dmem := by
  have hr := H.rsp
  have hrf : recFrame = 7816 := rfl
  have hrl : (lastRow a threads).toList.length = a.nTerms := by rw [Array.length_toList, Z.row]
  have nw : ∀ o n, o + n ≤ recFrame → NoWrap (fr m0 o) n := fun o n ho ↦ by
    unfold NoWrap fr
    rw [toNat_add_ofNat _ _ (by rw [H.sub (by omega)]; omega), H.sub (by omega)]
    omega
  obtain ⟨hc0, hc1, hc2⟩ := frWords3 h.closure.1
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := terms_src hT
  have e8 : fr m0 960 + 8#64 = fr m0 968 := (fr_off 960 8).symm
  have e16 : fr m0 960 + 16#64 = fr m0 976 := (fr_off 960 16).symm
  have f1 : WordAt m.dmem (fr m0 960 + 8#64) 8 ap.toNat := by rw [e8, hapN]; exact hc1
  have f2 : WordAt m.dmem (fr m0 960 + 16#64) 8 (lastRow a threads).toList.length := by rw [e16, hrl]; exact hc2
  exact ⟨⟨h.closure.2, hc0, f1, f2, w1, w2, w3, w4, w5, w6, fun i hi ↦ terms_map H hS hk hi, vecOf_es hT.gamma.1, hrowE, table_at hE hI htb hk tab55 (by decide +kernel)⟩, fun i hi ↦ claims_src hT hi,
    ⟨nw 752 8 (by decide), nw 960 24 (by decide), nw 1192 136 (by decide), hT.pats.1.2.2.2.2.2.1⟩, lift_shape hsh Z⟩

end

section
variable [Host] {rt : Runtime} {S Sd : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {pb : PsBufs} {sp : Sponge} {k kj threads : Nat} {st s0 : MachineState}

/-- **The patterns' weights are made.** Conditions not shown together: no state is given here that meets all the premises. -/
theorem patterns_job (hp : Placed recCode k) (hpj : Placed ProverX64V3Clmul.Whir.BasisTermsClosure03.code kj) (hd : DrainSpecMachine rt Sd cell sc.off) (hbud : rt.budget ≤ Sd + drainFrame) (hmem : MemSpecs rt rt.budget)
    (hSd : 104 ≤ Sd) (hS : Sd + drainFrame + 8 + recFrame ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hsh : TermsShape a.μ a.B.terms)
    (h : AtPatterns rt S σ T pool wp tb cell sc a m0 σ' lines pb sp threads st.data) (hpc : st.pc = Host.addrOf (k + 1397)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 1533) ∧ (∃ σ2 l2, AtWeights rt S σ T pool wp tb cell sc a m0 σ2 l2 pb sp threads st'.data) ∧ Reaches s0 st') st := by
  have hrf : recFrame = 7816 := rfl
  have hdr : drainFrame = 128 := rfl
  have hS8 : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have Z := zero_sizes hE threads
  have hk := h.base.kept
  have hsm := hsh.small.1
  have hw0 : 0 < a.weights := Nat.mul_pos (Nat.two_pow_pos _) hsh.pats
  have hw58 : a.weights < 2 ^ 58 := hsm
  have hp58 : a.B.terms.patterns.length < 2 ^ 58 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) hsm
  have hb58 : a.B.terms.nBlocks < 2 ^ 58 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hsh.pats) hsm
  have hmax : max a.B.terms.patterns.length 1 = a.B.terms.patterns.length := Nat.max_eq_left hsh.pats
  -- The terms and the last row.
  have hT := terms_now hE h.base h.lanes.terms
  obtain ⟨ap, hrow, hrowE⟩ := h.lanes.rowsA
  have hapw : ap = BitVec.ofNat 64 (wordOf st.data.dmem (fr m0 1336) 8) := by
    obtain ⟨_, -, h8, -⟩ := hrow
    rw [show fr m0 1336 = off (fr m0 1328) 8 from fr_off 1328 8, usize_word h8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hapN : ap.toNat = wordOf st.data.dmem (fr m0 1336) 8 := by rw [hapw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wordOf_lt _ _)]
  have hrl : (lastRow a threads).toList.length = a.nTerms := by rw [Array.length_toList, Z.row]
  have hrowH : Held (blkAt st.data.dmem (fr m0 1328) 24) ap (24 * (lastRow a threads).toList.length) := by
    obtain ⟨cap, v0, -, -, v1, -⟩ := id hrow
    refine .inr ⟨(ap, 24 * cap), ?_, rfl, Nat.mul_le_mul_left _ v1⟩
    have hc0 : cap ≠ 0 := by have v1 : (lastRow a threads).toList.length ≤ cap := v1; have := Z.terms.2; omega
    unfold blkAt
    rw [usize_word v0, ite_eq_right hc0, ← fr_off, ← hapw]
    exact List.mem_singleton_self _
  -- The held blocks: the output, then the rest.
  set rest := ringsBlocks a m0 1504 st.data ++ laneBlocks m0 1168 st.data ++ (stayBlocks a m0.dmem ++ pb.blocks) with hrest
  set bb : BitVec 64 × Nat := (reg st.data .rbp, 24 * a.weights) with hbb
  obtain ⟨own, hown⟩ : ∃ own, own = bb :: rest := ⟨_, rfl⟩
  have hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines own st.data := by
    have := h.base.kept
    rw [hown, hrest]
    simpa only [List.cons_append, List.nil_append, List.append_assoc] using this
  have hnd := own_nodup hk.own hk.la
  have hbm : bb ∈ own := hown ▸ List.mem_cons_self
  have hsub : ∀ b ∈ rest, b ∈ own := fun b hb ↦ hown ▸ List.mem_cons_of_mem _ hb
  have hne : ∀ b ∈ rest, b ∈ own ∧ b.1 ≠ bb.1 := fun b hb ↦ ⟨hsub b hb, fun he ↦ by
    have := own_inj hk.own hk.la (hsub b hb) hbm he
    rw [hown] at hnd
    exact (List.nodup_cons.mp hnd).1 (this ▸ hb)⟩
  have hstay : ∀ b ∈ stayBlocks a m0.dmem, b ∈ rest := fun b hb ↦ List.mem_append_right _ (List.mem_append_left _ hb)
  have hTr := hT.mono hstay
  have hlane : ∀ b ∈ blkAt st.data.dmem (fr m0 1328) 24, b ∈ rest := fun b hb ↦ List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hb))))
  have inR : ∀ {p : BitVec 64} {n : Nat} {q : BitVec 64}, Held rest p n → InRange p n q → InRegions rest q := fun hh hq ↦ by
    rcases hh with rfl | ⟨b, hb, rfl, hn⟩
    · exact absurd hq (Nat.not_lt_zero _)
    · exact ⟨b, hb, Nat.lt_of_lt_of_le hq hn⟩
  -- The job.
  set J := liftPatternsJob (at55 m0 st.data.dmem ap bb.1) a.B.terms (lastRow a threads).toList with hJ
  have hJw : J.w = a.B.terms.patterns.length := hmax
  have hJn : J.n = a.weights := rfl
  have htasks : tasks J = a.B.terms.nBlocks := by
    show (a.weights + max a.B.terms.patterns.length 1 - 1) / max a.B.terms.patterns.length 1 = _
    rw [hmax, show a.weights = a.B.terms.nBlocks * a.B.terms.patterns.length from rfl]
    have hP := hsh.pats
    generalize a.B.terms.patterns.length = P at hP ⊢
    rw [show a.B.terms.nBlocks * P + P - 1 = (P - 1) + a.B.terms.nBlocks * P by omega, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hpatL : a.B.terms.patterns.length < 2 ^ 64 := by omega
  have hsrc : J.Src st.data.dmem := patterns_src H hS8 hE hI htb hk hsh Z h hT hrowE hapN
  have hbody : ∀ {m : MachineData} {F' : Nat}, F' ≤ S → Lead m0 F' tb st.data m → FrSame m0 recFrame frN [] st.data.dmem m.dmem → ProverAsm.Whir.Open.ChunkBody site55 m0 recFrame own ro55 J m := fun hF hL hf ↦
    body_of (o1 := 288) (o2 := 400) (o3 := 752) (o4 := 3136) (Fr := fr55) (old := rest) H hk ((ro_of hE hI).sub fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact table_ro tab55) hS8 hbm rfl rfl h.chain.2.2 h.chain.2.1 (by
      have := h.chain.1
      exact this) (liftPatterns_ok _ _ _) (by rw [hJw]; exact hsh.pats) hw0 (by rw [htasks]; omega) (Nat.le_refl _) hsrc (fun q hq ↦ ?_) hne (by decide +kernel) hF hL hf
  swap
  · rcases hq with hq | hq | hq | hq | hq | ⟨i, hi, hq⟩ | ⟨i, hi, hq⟩ | hq
    · exact .inl ⟨(752, 8), by simp [fr55], hq⟩
    · exact .inl ⟨(960, 24), by simp [fr55], hq⟩
    · exact .inl ⟨(1192, 136), by simp [fr55], hq⟩
    · exact .inr (.inl (inR hTr.gamma.2 (by rw [Array.length_toList]; exact hq)))
    · exact .inr (.inl (inR (hrowH.mono fun b hb _ _ ↦ hlane b hb) hq))
    · refine .inr (.inl (inR hTr.pats.2 (part_range (o := 120 * i + 32) (n := 16) (by omega) hq)))
    · have hx := (hTr.pats.1.2.2.2.2.2.2 i hi).1.2
      refine .inr (.inl (inR hx ?_))
      have e : claims a.B.terms i = (a.B.terms.patterns[i]).claims := by rw [claims, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
      rw [← e]
      exact hq
    · exact .inr (.inr ⟨_, List.mem_cons_self, hq⟩)
  -- `IN_TASK` is set.
  have Ro := site_ro (sc := sc) hE hI vt55
  have hto : ¬ InRange (addrOf topologyLabel) topoBytes (itAt tb) := fun hx ↦ Ro.off H (.inl (.inr (.inl hx)))
  refine start_step H hAr hS8 hto hp hk (x := fun _ ↦ BitVec.ofNat 64 a.B.terms.nBlocks) (ok := fun S' ↦ [Reg64.r13, .r14, .rbp, .r15].all (fun r ↦ S'.reg r == (match r with | .r13 => some (.ptr 2 0) | .r14 => some (.var 20) | r => some (.reg r))) = true)
    (lim := [(2, 0, 1)]) wA55 rfl rfl rfl rfl rfl rfl (fun _ _ w hw ↦ absurd hw List.not_mem_nil) (fun perf eff p hp' ↦ ?_) (fun p hp' ↦ .inr (List.mem_singleton.mp hp')) (by decide +kernel) (fun perf eff hTT hc ↦ two_threads hTT hE.few.2.2 hc.1) hpc hr
    fun s1 S' perf eff hok hL hf rg _ hpc1 hr1 ↦ ?_
  · simp only [atA55, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (h.r13.trans (ptr20 m0 tb perf eff _ st.data).symm)
    · exact .inr h.r14
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨g13, g14, gbp, g15⟩ := hok
  have q13 : reg s1.data .r13 = itAt tb := (rg .r13 g13).trans (ptr20 m0 tb perf eff _ st.data)
  have q14 : reg s1.data .r14 = BitVec.ofNat 64 (tasks J) := by rw [htasks]; exact rg .r14 g14
  have hf' : FrSame m0 recFrame frN [] st.data.dmem s1.data.dmem := hf
  have hT0 : 0 < T := by
    obtain ⟨⟨_, _, -, -, -, -, t⟩, -⟩ := topo_readOk H hAr hk
    exact t
  refine job_go H hAr hp site55_ok rfl Ro ((ro_of hE hI).sub fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact table_ro tab55) hd hbud hS hT0 hmem (fun T cell ↦ gotRun_of (liftPatterns_run kj hpj rt Sd T _ cell _ _ _ _ hSd)) hk hL hf'
    ⟨by decide, by decide, rfl, rfl⟩ (fun {m F'} hF _ hL' hf2 ↦ hbody hF hL' (by have := hf'.trans hf2; exact this)) (by rw [hJw]; exact hsh.pats) (fun _ _ _ _ ↦ rfl) q14 (AL := atB 1523 1531) (AX := atClr 1531) hpc1 hr1 (kr := [.r13, .rbp, .r15]) ?_ wB55 rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (.inr ⟨_, _, _, rfl, fun hc ↦ ?_⟩) (by decide +kernel) wE55 (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl ?_ (fun w hw ↦ absurd hw List.not_mem_nil) (h.more (8, _) List.mem_cons_self) (by decide) (own2 := rest) hsub
    (fun x hx q hq ho ↦ (hne x hx).2 (by rw [ProverAsm.Whir.Open.own_eq hk (hsub x hx) hbm hq ho])) fun s2 σ2 l2 hM hnew _ hkr hpc2 hr2 ↦ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · refine ⟨by simp [calleeRegs], .rel 8, by simp [site55], ?_⟩
      have w8 : FrWord m0 8 (itAt tb).toNat s1.data := hf'.frWord (h.more (8, _) List.mem_cons_self) rfl (by decide)
      show BitVec.ofNat 64 (wordOf s1.data.dmem (fr m0 8) 8) = _
      rw [w8.2, BitVec.ofNat_toNat, BitVec.setWidth_eq, q13]
    · exact ⟨by simp [calleeRegs], .sav 16, by simp [site55], rfl⟩
    · exact ⟨by simp [calleeRegs], .kept, by simp [site55], rfl⟩
  · have h1 := ofNat_inj64 (by omega) (by decide) (BitVec.and_self.symm.trans ((is_eq hc.1).mpr rfl) : BitVec.ofNat 64 (tasks J) = BitVec.ofNat 64 0)
    rw [htasks] at h1
    have := Nat.two_pow_pos (a.B.terms.laneVars - a.B.terms.lowVars)
    unfold ProverAsm.Model.Whir.StackOpen.Terms.nBlocks at h1
    omega
  · intro p hp'
    simp only [atClr, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact .inl rfl
    · exact .inr ⟨rfl, by simp, q13⟩
  have rbp : reg s2.data .rbp = reg st.data .rbp := (hkr .rbp (by simp)).trans (rg .rbp gbp)
  have r15 : reg s2.data .r15 = reg st.data .r15 := (hkr .r15 (by simp)).trans (rg .r15 g15)
  have hX : LiftBase rt S σ T pool wp tb cell sc a m0 σ2 l2 pb sp threads 1504 [(reg s2.data .rbp, 24 * a.weights)] s2.data :=
    h.toLiftBase.keep hM (by rw [hown, rbp]; simp only [hrest, hbb, List.cons_append, List.nil_append]) (fun b hb ↦ hb) (by decide +kernel) (by decide) ((hkr .r13 (by simp)).trans q13)
  refine .done _ ⟨hpc2, ⟨σ2, l2, { toLiftBase := hX, rbp := rbp ▸ h.rbp, r15 := r15.trans h.r15, pats := hM.word h.pats (by decide) (by decide), ringsLen := hM.word h.ringsLen (by decide) (by decide), weights := ?_ }⟩, hr2⟩
  rw [rbp]
  have hlw : (a.B.terms.patternWeights (lastRow a threads)).toList.length = a.weights := by rw [Array.length_toList, ProverAsm.Model.Whir.StackOpen.size_patternWeights]; rfl
  have hbw := (ProverAsm.Whir.Open.own_live hk hbm).2.1
  refine es_of (by rw [hlw]; exact hbw) fun j hj i hi ↦ ?_
  rw [hlw] at hj
  refine (hnew j hj i hi).trans ?_
  show some (((a.B.terms.patternWeights (lastRow a threads).toList.toArray).getD j 0).toBytes.getD i 0) = _
  rw [Array.toArray_toList, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD (l := (a.B.terms.patternWeights (lastRow a threads)).toList), Array.getElem?_toList]

end

#guard_axioms patterns_job

end

end ProverAsm.Whir.Rec.Zero
