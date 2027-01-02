module

public import ProverAsm.Whir.Rec.Weights.DenseRooms
public import ProverAsm.Whir.Rec.Weights.DenseStart
import ProverAsm.Heavy

/-!
# The dense expansion of the queries: its setup (x86-64)

`dense_setup`: from the start of the dense arm (directive 4697) to its loop over the queries (directive 5199) with the six buffers of `RoomWords`, or to the end at a refused allocation.
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverX64V3Clmul.Whir.Open
open ProverAsm.Contract.Layout.F64Inv (InvTablesSpec)
open ProverX64V3Clmul.Whir.EvalSk (SkSpec)
open LeanVM.Parameters

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ranges of the frame that the setup writes. -/
def setupL : List (Nat × Nat) :=
  [(16, 24), (72, 80), (120, 168), (248, 280), (288, 312), (336, 368), (440, 448), (456, 464), (520, 536), (552, 560), (600, 608), (656, 664), (720, 728), (840, 848), (1880, 1888), (3136, 3144)]

/-- **The words of the loop over the queries that it does not write**: `mu` variables, `q` queries at `qp`; the values of the normalization at `sp`, their inverses at `ip`, and the buffers of the low tensors, the high tensors, the
normalization of a query and its tensor at `lp`, `hp`, `np`, `tp`. -/
structure LoopWords (m0 : MachineData) (mu q : Nat) (qp sp ip lp hp np tp : BitVec 64) (m : MachineData) : Prop where
  w72 : FrWord m0 72 np.toNat m
  w120 : FrWord m0 120 (mu + 1) m
  w128 : FrWord m0 128 sp.toNat m
  w136 : FrWord m0 136 (highN mu q) m
  w144 : FrWord m0 144 hp.toNat m
  w160 : FrWord m0 160 mu m
  w168 : FrWord m0 168 q m
  w248 : FrWord m0 248 ip.toNat m
  w256 : FrWord m0 256 (lowN mu q) m
  w264 : FrWord m0 264 lp.toNat m
  w272 : FrWord m0 272 (lowN mu q) m
  w288 : FrWord m0 288 (2 ^ (mu / 2)) m
  w296 : FrWord m0 296 tp.toNat m
  w336 : FrWord m0 336 (mu + 1) m
  w344 : FrWord m0 344 sp.toNat m
  w352 : FrWord m0 352 (mu + 1) m
  w360 : FrWord m0 360 mu m
  w440 : FrWord m0 440 (mu - mu / 2) m
  w456 : FrWord m0 456 (padOf q) m
  w520 : FrWord m0 520 (mu / 2 * 2) m
  w528 : FrWord m0 528 mu m
  w552 : FrWord m0 552 (mu / 2) m
  w600 : FrWord m0 600 mu m
  w656 : FrWord m0 656 (mu - 1) m
  w720 : FrWord m0 720 (off qp (8 * q)).toNat m
  w840 : FrWord m0 840 q m

/-- The blocks of the dense arm. -/
def denseBlocks (mu q : Nat) (sp ip lp hp np tp : BitVec 64) : List (BitVec 64 × Nat) :=
  [(tp, 8 * 2 ^ (mu / 2)), (np, 8 * mu), (hp, 8 * highN mu q), (lp, 8 * lowN mu q), (ip, 8 * (mu + 1)), (sp, 8 * (mu + 1))]

end

public section

variable [Host] {rt : Runtime} {S Sr Sk Sm N : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k ks : Nat} {st s0 : MachineState}

/-- **The setup of the dense expansion.** -/
theorem dense_setup (hp : Placed recCode k) (hsk : SkSpec ks rt Sk) (halloc : RustAllocSpec rt Sr) (hms : MemsetSpec rt Sm) (hinv : InvTablesSpec N) (hN : ProverX64V3Clmul.Field.Inv.invStack ≤ N)
    (hSk : Sk + (recFrame + 8) ≤ S) (hSr : Sr + (recFrame + 8) ≤ S) (hSm : Sm + (recFrame + 8) ≤ S) (hNS : N + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0)
    (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own st.data) {mu q : Nat} {qp : BitVec 64}
    (hmu0 : 0 < mu) (hmu : mu < 31) (hq0 : 0 < q) (hq : q ≤ 1000) (w160 : FrWord m0 160 mu st.data) (w168 : FrWord m0 168 q st.data) (w200 : FrWord m0 200 qp.toNat st.data)
    (r14 : reg st.data .r14 = BitVec.ofNat 64 q) (r12 : reg st.data .r12 = BitVec.ofNat 64 (2 ^ 63)) (hdi : reg st.data .rdi = slot m0 recFrame 336) (hsi : reg st.data .rsi = BitVec.ofNat 64 mu)
    (hpc : st.pc = Host.addrOf (k + 4697)) (hr : Reaches s0 st) {R : MachineState → Prop} (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ'' sp ip lp hp np tp, Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem own recFrame σ'' lines' (denseBlocks mu q sp ip lp hp np tp ++ own) setupL st'.data → st'.pc = Host.addrOf (k + 5199) →
      reg st'.data .r12 = qp → reg st'.data .r15 = BitVec.ofNat 64 0 → LoopWords m0 mu q qp sp ip lp hp np tp st'.data → FrWord m0 152 0 st'.data → FrWord m0 304 0 st'.data → FrWord m0 200 qp.toNat st'.data →
      lp ≠ 0 ∧ hp ≠ 0 ∧ np ≠ 0 ∧ tp ≠ 0 → lp.toNat % 8 = 0 →
      Has (mu + 1) (fun j ↦ kn (skOf mu j)) sp st'.data → Has (mu + 1) (fun j ↦ kn (skOf mu j)⁻¹) ip st'.data → Has (lowN mu q) (fun _ ↦ 0) lp st'.data → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hPm := (lowN_le hmu hq0 hq).2
  have hQm := (highN_le hmu hq0 hq).2
  refine dense_start hp hsk halloc hinv hN hSk hSr hNS hE hI htb hk hmu w160 w168 r14 hdi hsi hpc hr stop fun s1 σ1 sp ip hM1 hpc1 h15 h12 X1 hr1 ↦ ?_
  have u1 : ∀ {o x : Nat}, clear invL o = true → o + 8 ≤ frN → FrWord m0 o x st.data → FrWord m0 o x s1.data := fun h h' hw ↦ hM1.word hw h h'
  refine room_low hp halloc hms hSr hSm hE hI htb hM1.kept hmu hq0 hq (u1 (by decide) (by decide) w168) X1.w600 h15 (h12.trans r12) hpc1 hr1 stop
    fun s2 σ2 lp hM2 hpc2 rbp2 r142 r132 r152 b16 b160 b456 b552 hl0 hl8 hz2 hr2 ↦ ?_
  have u2 : ∀ {o x : Nat}, clear lowL o = true → o + 8 ≤ frN → FrWord m0 o x s1.data → FrWord m0 o x s2.data := fun h h' hw ↦ hM2.word hw h h'
  have w168' := u2 (by decide) (by decide) (u1 (by decide) (by decide) w168)
  have w200' := u2 (by decide) (by decide) (u1 (by decide) (by decide) w200)
  refine room_high hp halloc hSr hE hI htb hM2.kept hmu hq0 hq (by omega) b16 b160 w168' rbp2 r142 r132 r152 hpc2 hr2 stop fun s3 σ3 hp' hM3 hpc3 rax3 hh0 _ r123 c256 c264 c272 c440 hr3 ↦ ?_
  have u3 : ∀ {o x : Nat}, clear highL o = true → o + 8 ≤ frN → FrWord m0 o x s2.data → FrWord m0 o x s3.data := fun h h' hw ↦ hM3.word hw h h'
  refine room_sks hp halloc hms hSr hSm hE hI htb hM3.kept hmu0 hmu (by omega) (u3 (by decide) (by decide) b16) (u3 (by decide) (by decide) b160) (u3 (by decide) (by decide) b552) rax3 r123 hpc3 hr3 stop
    fun s4 σ4 np hM4 hpc4 hn0 _ r154 d136 d144 d152 d360 d72 hr4 ↦ ?_
  have u4 : ∀ {o x : Nat}, clear sksL o = true → o + 8 ≤ frN → FrWord m0 o x s3.data → FrWord m0 o x s4.data := fun h h' hw ↦ hM4.word hw h h'
  have u24 : ∀ {o x : Nat}, clear highL o = true → clear sksL o = true → o + 8 ≤ frN → FrWord m0 o x s2.data → FrWord m0 o x s4.data := fun h1 h2 h' hw ↦ u4 h2 h' (u3 h1 h' hw)
  refine room_tens hp halloc hSr hE hI htb hM4.kept hmu0 hmu hq0 hq (u24 (by decide) (by decide) (by decide) b16) (u24 (by decide) (by decide) (by decide) b160) (u24 (by decide) (by decide) (by decide) w168')
    (u24 (by decide) (by decide) (by decide) w200') (u24 (by decide) (by decide) (by decide) (u2 (by decide) (by decide) X1.w120)) r154 hpc4 hr4 stop
    fun s5 σ5 tp hM5 hpc5 ht0 _ r125 r155 e288 e296 e304 e520 e528 e656 e720 hr5 ↦ ?_
  have u5 : ∀ {o x : Nat}, clear tensL o = true → o + 8 ≤ frN → FrWord m0 o x s4.data → FrWord m0 o x s5.data := fun h h' hw ↦ hM5.word hw h h'
  have u25 : ∀ {o x : Nat}, clear highL o = true → clear sksL o = true → clear tensL o = true → o + 8 ≤ frN → FrWord m0 o x s2.data → FrWord m0 o x s5.data := fun h1 h2 h3 h' hw ↦ u5 h3 h' (u24 h1 h2 h' hw)
  have u15 : ∀ {o x : Nat}, clear lowL o = true → clear highL o = true → clear sksL o = true → clear tensL o = true → o + 8 ≤ frN → FrWord m0 o x s1.data → FrWord m0 o x s5.data := fun h0 h1 h2 h3 h' hw ↦
    u25 h1 h2 h3 h' (u2 h0 h' hw)
  have hM35 := (hM3.trans hM4).trans hM5
  have hM25 := hM2.trans hM35
  have hks : ∀ {F : Nat → Nat} {p : BitVec 64}, (p, 8 * (mu + 1)) ∈ (ip, 8 * (mu + 1)) :: (sp, 8 * (mu + 1)) :: own → Has (mu + 1) F p s1.data → Has (mu + 1) F p s5.data := fun hm h ↦
    h.same fun i hi ↦ hM25.same _ hm _ (inRange_lt' (by omega))
  refine cont s5 σ5 sp ip lp hp' np tp ((hM1.trans hM25).norm (by decide)) hpc5 r125 r155 ?_ (u5 (by decide) (by decide) d152) e304 (u25 (by decide) (by decide) (by decide) (by decide) w200') ⟨hl0, hh0, hn0, ht0⟩ hl8
    (hks (List.mem_cons_of_mem _ List.mem_cons_self) X1.sks) (hks List.mem_cons_self X1.invs) (hz2.same fun i hi ↦ hM35.same _ List.mem_cons_self _ (inRange_lt' (by omega))) hr5
  exact
    { w72 := u5 (by decide) (by decide) d72, w120 := u15 (by decide) (by decide) (by decide) (by decide) (by decide) X1.w120, w128 := u15 (by decide) (by decide) (by decide) (by decide) (by decide) X1.w128
      w136 := u5 (by decide) (by decide) d136, w144 := u5 (by decide) (by decide) d144, w160 := u25 (by decide) (by decide) (by decide) (by decide) b160, w168 := u25 (by decide) (by decide) (by decide) (by decide) w168'
      w248 := u15 (by decide) (by decide) (by decide) (by decide) (by decide) X1.w248, w256 := u5 (by decide) (by decide) (u4 (by decide) (by decide) c256), w264 := u5 (by decide) (by decide) (u4 (by decide) (by decide) c264)
      w272 := u5 (by decide) (by decide) (u4 (by decide) (by decide) c272), w288 := e288, w296 := e296, w336 := u15 (by decide) (by decide) (by decide) (by decide) (by decide) X1.cap
      w344 := u15 (by decide) (by decide) (by decide) (by decide) (by decide) X1.ptr, w352 := u15 (by decide) (by decide) (by decide) (by decide) (by decide) X1.len, w360 := u5 (by decide) (by decide) d360
      w440 := u5 (by decide) (by decide) (u4 (by decide) (by decide) c440), w456 := u25 (by decide) (by decide) (by decide) (by decide) b456, w520 := e520, w528 := e528, w552 := u25 (by decide) (by decide) (by decide) (by decide) b552
      w600 := u15 (by decide) (by decide) (by decide) (by decide) (by decide) X1.w600, w656 := e656, w720 := e720, w840 := u15 (by decide) (by decide) (by decide) (by decide) (by decide) X1.w840 }

#guard_axioms dense_setup

end

end ProverAsm.Whir.Rec.Weights
