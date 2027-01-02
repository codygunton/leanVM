module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.PlainRun
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.SkipRun
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.PhaseModel
import ProverAsm.Heavy

/-!
# The skip phase of `prove_layer` in the run, `2425` to `2952` (x86-64)

- `SumsCut`: the ternary points' sums of the specification at `Z`, the state from which the skip rounds start;
- `AtStart.site_at`: at `2557` the run has all that the site of `skip_sums` asks;
- `merge_run`: from the dispatch's end (`2689`) to `SumsCut`;
- `groups_to_sums`: from the groups' weights to `SumsCut`, or a refused allocation.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Model.KeccakGkr.Stage (LayerState layerView packLog)
open ProverAsm.Model.KeccakGkr.Callees (toF toE_toF basisAt)
open ProverAsm.Model.KeccakGkr.Clmul (mixedTotals wordsPoly_congr eval_eq)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt add_add_ofNat wBytes
open ProverX64V3Clmul.KeccakGkr.Prove (used_shared eq_add_of_inRange inRange_of_lt add_add_ofNat)
open ProverX64V3Clmul.KeccakGkr.Skip (SkipModel SkipB skipCalls SkipStop)
open ProverX64V3Clmul.KeccakGkr.WitLayer (WitV)
open ProverX64V3Clmul.Field.Powers (F192At)
open ProverAsm.FieldE (F192)
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr
open Row (LayerArgs LayerRefused layerJobCodes layerJobAllocs lf)

set_option Elab.async false

@[expose] public section

/-- The ranges of `WordsR`. -/
abbrev wordsRR : List (Nat × Nat) := [(8, 16), (640, 648), (1416, 1432), (992, 1000), (1888, 1912), (1648, 1664), (1000, 1008)]

/-- What the skip phase keeps of the frame. -/
abbrev sumsR : List (Nat × Nat) := fldR ++ (344, 352) :: wordsRR ++ commonR

/-- **The ternary points' sums** (2952), at `Z`: those of the specification's layer, at the binary points the packs' own. The workers' slots, the merged totals, the tables and the groups' weights are freed. -/
structure SumsCut [Kraken.Labels] (rt : Runtime) (S : Nat) (a : LayerArgs) (d : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs1) (q e p Z : BitVec 64) (x : LayerState) (sp : Sponge)
    (pf : List UInt8) (pv : VecHdr) (σc : RtState) (m : MachineData) : Prop extends Common rt S a d 0 m0 lines P ((Z, 1944) :: polyBlocks P q e p) x sp pf pv σc m where
  rsp : rspOf m = lf m0 0
  rbx : reg m .rbx = Z
  wordsR : WordsR a m0 P d x m.dmem
  field : PowerFieldAt m0 q e x.s m.dmem
  polysPtr : FW m0 m 344 p.toNat
  polys : PolysAt a p x.s m.dmem
  sums : SumsE m.dmem Z (ProverAsm.Model.KeccakGkr.Layer.skipSums (layerView a.witness) d a.claim x.s (ProverAsm.Model.KeccakGkr.Layer.binarySums a.claim (perPackOf a d) x.s))

end

public section

/-! ## The stops -/

theorem skip_calls : (SkipClmulSkipBlockClosure1.b9Offset - 1, some "malloc@GOTPCREL") ∈ ProverAsm.Runtime.callsIn SkipClmulSkipBlockClosure1.code 0 SkipClmulSkipBlockClosure1.code.length ∧
    (SkipClmulSkipBlockClosure1.b18Offset - 1, some "malloc@GOTPCREL") ∈ ProverAsm.Runtime.callsIn SkipClmulSkipBlockClosure1.code 0 SkipClmulSkipBlockClosure1.code.length ∧
    (SkipClmulSkipBlockClosure1.b27Offset - 1, some "malloc@GOTPCREL") ∈ ProverAsm.Runtime.callsIn SkipClmulSkipBlockClosure1.code 0 SkipClmulSkipBlockClosure1.code.length ∧
    (SkipClmulSkipBlockClosure1.b37Offset - 1, some "posix_memalign@GOTPCREL") ∈ ProverAsm.Runtime.callsIn SkipClmulSkipBlockClosure1.code 0 SkipClmulSkipBlockClosure1.code.length ∧
    (SkipClmulSkipBlockClosure1.b41Offset - 1, some "calloc@GOTPCREL") ∈ ProverAsm.Runtime.callsIn SkipClmulSkipBlockClosure1.code 0 SkipClmulSkipBlockClosure1.code.length := by decide +kernel

/-- **A stop of the job is an end of `prove_layer`.** -/
theorem skip_stop [Host] {k kJ k1 k3 k4 : Nat} (h1 : Placed ProverPartClosure1.code k1) (h2 : Placed SkipClmulSkipBlockClosure1.code kJ) (h3 : Placed ProverSumsClosure1.code k3) (h4 : Placed ProverSumsClosure12.code k4)
    {s0 s : MachineState} (h : SkipStop kJ s) : LayerRefused k s0 s := by
  obtain ⟨x, hx, r, r1, r2, r3, r4⟩ := h
  have hks : List.Forall₂ (fun F k ↦ Placed F k) layerJobCodes [k1, kJ, k3, k4] := .cons h1 (.cons h2 (.cons h3 (.cons h4 .nil)))
  have hj : SkipClmulSkipBlockClosure1.code ∈ layerJobCodes := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have key : ∀ i, (i, some "malloc@GOTPCREL") ∈ ProverAsm.Runtime.callsIn SkipClmulSkipBlockClosure1.code 0 SkipClmulSkipBlockClosure1.code.length → x = .c "malloc" (Host.addrOf (kJ + (i + 1))) VecExit → LayerRefused k s0 s := fun i hi e ↦ by
    subst e
    have hm := mem_libs (k := kJ) hi (f := "malloc") (fails := (· = 0)) rfl
    obtain ⟨calls, hc, hm⟩ := jobs_mem hks (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hm
    exact .inr ⟨calls, hc, _, hm, r, r1, r2, r3, .inl r4⟩
  simp only [skipCalls, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with e | e | e | e | e
  · exact key _ skip_calls.1 e
  · exact key _ skip_calls.2.1 e
  · exact key _ skip_calls.2.2.1 e
  · subst e
    have hm := mem_libs (k := kJ) skip_calls.2.2.2.1 (f := "posix_memalign") (fails := fun v ↦ v.setWidth 32 ≠ 0) rfl
    obtain ⟨calls, hc, hm⟩ := jobs_mem hks (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hm
    exact .inr ⟨calls, hc, _, hm, r, r1, r2, r3, .inr r4⟩
  · subst e
    have hm := mem_libs (k := kJ) skip_calls.2.2.2.2 (f := "calloc") (fails := (· = 0)) rfl
    obtain ⟨calls, hc, hm⟩ := jobs_mem hks (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hm
    exact .inr ⟨calls, hc, _, hm, r, r1, r2, r3, .inl r4⟩

section
variable [Host] {rt : Runtime} {S d P k kJ kL kn kp k1 k3 k4 S0 Sj Sj' : Nat} {a : LayerArgs} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {Q : Ptrs1} {t e p g q : BitVec 64} {x : LayerState} {sp : Sponge} {pf : List UInt8} {pv : VecHdr}
  {σc σ1 : RtState} {V : WitV} {st s1 : MachineState}

/-- **At the dispatch's head the run has all that the site asks.** -/
theorem AtStart.site_at (he : LEntry (a.call rt S m0)) (N : Nums (a.call rt S m0) P d) (J : JobFile (a.call rt S m0)) (hK : SiteFit skipK) (W : WitM (a.call rt S m0) P V) (H : GroupsCut rt S a d m0 lines Q t e p g x sp pf pv σc st.data)
    (A : AtStart k (a.call rt S m0).dc (Plain (a.call rt S m0).dc σc st.data) (skipM a d V x.s) (WitLayer.WitAt (a.call rt S m0).wit V) (WitLayer.WitFp (a.call rt S m0).wit V) p Q.rounds (a.call rt S m0).wit g σc lines st.data q σ1 s1) :
    SkipAt k (a.call rt S m0) (skipM a d V x.s) V p Q.rounds g q lines ((q, 128 * (a.call rt S m0).X.T) :: (g, 24 * nGroups a) :: polyBlocks Q t e p) sp pf pv σ1 s1 := by
  have R := AtStart.run he H.run A
  have hws : (skipM a d V x.s).ws.size = 1600 := by
    show (ProverAsm.Model.KeccakGkr.Callees.weightPolys (basisAt x.s) a.claim).size = 1600
    unfold ProverAsm.Model.KeccakGkr.Callees.weightPolys
    rw [Array.size_map, List.size_toArray]; exact N.weights
  have hrd : (skipM a d V x.s).W.rounds (skipM a d V x.s).step = [12 - d, 24 - d] := view_rounds N
  have hw : a.witness.written ≤ 2 ^ (P - 5) := N.written
  have h46 : 2 ^ (P - 5) ≤ 2 ^ 46 := Nat.pow_le_pow_right (by decide) (by have := N.high; omega)
  have fr : ∀ {y : BitVec 64} {o n : Nat}, InRange ((a.call rt S m0).l + BitVec.ofNat 64 o) n y → 1000 ≤ o → o + n ≤ 74480 → SiteByte skipK (a.call rt S m0) lines σ1 s1.data y := fun {y o n} h h1 h2 ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange h
    rw [add_add_ofNat]
    exact site_frame hK he R (by omega) (by omega) fun s hs ↦ .inr (by
      have : ∀ s ∈ skipK.slots, s.1 + s.2.1 ≤ 1000 := by decide
      have := this s hs
      omega)
  have bl : ∀ {b : Region} {y}, b ∈ (q, 128 * (a.call rt S m0).X.T) :: (g, 24 * nGroups a) :: polyBlocks Q t e p → InRange b.1 b.2 y → SiteByte skipK (a.call rt S m0) lines σ1 s1.data y := fun hb hy ↦ site_block hK he R hb hy
  have ro : ∀ {y}, RoB (a.call rt S m0) y → SiteByte skipK (a.call rt S m0) lines σ1 s1.data y := fun hy ↦ site_ro hK he R hy
  refine ⟨R, List.mem_cons_self .., A.head, A.site, fun y hy ↦ ?_, A.ptr, ?_, rfl, fun s hs r hr ↦ ?_⟩
  · rcases hy with hy | hy
    · rcases hy with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · exact fr (o := 1152) h (by decide) (by decide)
      · exact fr (o := 11472) h (by decide) (by decide)
      · exact fr (o := 3024) h (by decide) (by decide)
      · exact fr (o := 1264) h (by decide) (by decide)
      · exact fr (o := 49872) h (by decide) (by decide)
      · exact fr (o := 1800) h (by decide) (by decide)
      · exact fr (o := 1024) h (by decide) (by decide)
      · exact fr (o := 1104) h (by decide) (by decide)
      · exact fr (o := 2448) h (by decide) (by decide)
      · exact ro (.of_img he J.free ⟨_, idx_img, h⟩)
      · exact fr (o := 1152) h (by decide) (by decide)
      · rw [hws] at h; exact bl (b := (p, 38400)) (by simp [polyBlocks]) h
      · rw [hrd] at h; exact bl (b := (Q.rounds, 16)) (by simp [polyBlocks, fieldBlocks, Ptrs1.blocks]) h
      · exact bl (b := (g, 24 * nGroups a)) (by simp) h
      · exact ro (ro_const he J.free h)
      · exact ro (.of_rd he N.rd (W.rd y h))
      · exact h.elim
    · exact bl (b := (q, 128 * (a.call rt S m0).X.T)) (by simp) hy
  · show ((skipM a d V x.s).W.rounds (skipM a d V x.s).step).length * a.witness.written < 2 ^ 48
    rw [hrd]; show 2 * _ < _; omega
  · rw [hrd] at hs ⊢
    have hs : s < 2 := hs
    have hr : r < a.witness.written := hr
    refine (W.has _ ?_ r (by omega)).1
    interval_cases s
    · show 12 - d ≤ 24; omega
    · show 24 - d ≤ 24; omega

omit [Host] in
/-- The value of a total is that of its seven words. -/
theorem sumsAt_congr {D : DataMem} {Z : BitVec 64} {s : F192} {v w : ℕ → ℕ → BitVec 64} {bin : ℕ → F192} (h : SumsAt D Z s v bin) (hv : ∀ i < 65, ∀ t < 7, v i t = w i t) : SumsAt D Z s w bin :=
  ⟨fun j hj ↦ by
    obtain ⟨e, h1, h2⟩ := h.1 j hj
    refine ⟨e, h1, h2.trans ?_⟩
    unfold evV
    rw [show (56 : ℕ) = 8 * 7 from rfl, eval_eq, eval_eq, wordsPoly_congr (hv j hj)], h.2⟩

set_option maxHeartbeats 800000 in
/-- **From the dispatch's end to the ternary points' sums** (`2689` to `2952`), or a refused allocation. `RBP` is a premise of the cut: `tail_run` does not say that it is kept. -/
theorem merge_run (hp : Placed Row.layerCode k) (he : LEntry (a.call rt S m0)) (N : Nums (a.call rt S m0) P d) (J : JobFile (a.call rt S m0)) (hK : SiteFit skipK) (W : WitM (a.call rt S m0) P V) (L : Lib (a.call rt S m0) S0)
    (hpn : Placed PolyEvalNew.code kn) (hpp : Placed ProverX64V3Clmul.Field.FieldPowers.code kp) (hmv : MemmoveSpec rt S0) (hfit : Fits (a.call rt S m0) (S0 + PolyEval.frameBytes + Field.Powers.powersFrame))
    (H : GroupsCut rt S a d m0 lines Q t e p g x sp pf pv σc st.data)
    (A : AtStart k (a.call rt S m0).dc (Plain (a.call rt S m0).dc σc st.data) (skipM a d V x.s) (WitLayer.WitAt (a.call rt S m0).wit V) (WitLayer.WitFp (a.call rt S m0).wit V) p Q.rounds (a.call rt S m0).wit g σc lines st.data q σ1 s1)
    {σ2 : RtState} {lines' : Nat → BitVec 64 × Nat} {pl : ℕ → Option Skip.Place} {tv : ℕ → ℕ → ℕ → BitVec 64} {s2 : MachineState} (E : SkipEnd k (a.call rt S m0) (skipM a d V x.s) q σ1 lines s1.data σ2 lines' pl tv s2) :
    Eventually (step1 Host.exe) (OutL k s2 fun s3 ↦ s3.pc = Host.addrOf (k + 2952) ∧ ∃ Z σ', reg s3.data .rbp = rspOf m0 - 8#64 → SumsCut rt S a d m0 lines' Q t e p Z x sp pf pv σ' s3.data) s2 := by
  have HA := AtStart.site_at he N J hK W H A
  obtain ⟨R2', C⟩ := E.cut he J hK HA
  have TW := H.tail he N J
  have hR := H.run
  have hR1 := HA.run
  set c := a.call rt S m0 with hc
  set rest : List Region := (g, 24 * nGroups a) :: polyBlocks Q t e p with hrest
  set Ls : List Region := mBlocks pl 0 c.X.T ++ [(q, 128 * c.X.T)] with hLs
  have R2 : LRun c lines' (Ls ++ rest) sp pf pv σ2 s2.data := by rw [hLs, List.append_assoc]; exact R2'
  have hgr : (g, 24 * nGroups a) ∈ rest := List.mem_cons_self ..
  have hmL : ∀ {b}, b ∈ Ls → b ∈ Ls ++ rest := fun h ↦ List.mem_append_left _ h
  have hmR : ∀ {b}, b ∈ rest → b ∈ Ls ++ rest := fun h ↦ List.mem_append_right _ h
  have hpw := List.pairwise_append.mp R2.blApart
  have hdis : ∀ b ∈ Ls, ∀ b' ∈ rest, ∀ y, InRange b'.1 b'.2 y → ¬InRange b.1 b.2 y := fun b hb b' hb' y h1 h2 ↦
    ProverX64V3Clmul.Runtime.not_inRange_of_apart (hpw.2.2 b hb b' hb') (R2.blockReg he (hmL hb)).2.2.1 (R2.blockReg he (hmR hb')).2.2.1 h1 h2
  let X : BitVec 64 → Prop := fun y ↦ Plain c.dc σ2 s2.data y ∧ ¬InRegions Ls y
  have hXr : ∀ {b y}, b ∈ rest → InRange b.1 b.2 y → X y := fun {b y} hb hy ↦ ⟨R2.blockKeep he (hmR hb) hy, fun ⟨b', hb', hy'⟩ ↦ hdis b' hb' b hb y hy hy'⟩
  have L0 := R2.lst he (r := 16) E.site.rsp E.site.df
  have hp2 : Hp c.dc 16 X Ls [(0, 16)] s2.data σ2 s2.data :=
    ⟨L0.sub (by
      rintro y (h | ⟨b, hb, h⟩)
      · exact h.1
      · exact R2.blockKeep he (hmL hb) h), fun b hb ↦ (R2.blocks b (hmL hb)).1, fun b hb y hy h ↦ h.2 ⟨b, hb, hy⟩⟩
  have hnd : Ls.Nodup := hpw.1.imp_of_mem fun {b b'} hb _ h e ↦ by
    subst e
    have := (R2.blocks b (hmL hb)).2.1
    unfold Apart at h; omega
  have hXo : ∀ y, RoB c y → OffG X g (24 * nGroups a) y := fun y hy ↦ ⟨⟨plain_ro he R2 hy, fun ⟨b, hb, h⟩ ↦ ro_block R2 hy (hmL hb) h⟩, ro_block R2 hy (hmR hgr)⟩
  have w2 : ∀ {o v : Nat}, o + 8 ≤ 74480 → 88 ≤ o → WordAt s1.data.dmem (c.dc.base + BitVec.ofNat 64 o) 8 v → WordAt s2.data.dmem (c.dc.base + BitVec.ofNat 64 o) 8 v := fun {o v} h1 h2 h ↦ C.word h1 (fun i hi ab hab ↦ by
    have := (by decide : ∀ ab ∈ siteDr skipK, ab.2 ≤ 88) ab hab; omega) h
  have f2 : ∀ {o : Nat} {y : F192}, o + 24 ≤ 74480 → 88 ≤ o → (∀ ab ∈ stDirty, o + 24 ≤ ab.1 ∨ ab.2 ≤ o) → F192At st.data.dmem (c.dc.base + BitVec.ofNat 64 o) y → F192At s2.data.dmem (c.dc.base + BitVec.ofNat 64 o) y := fun {o y} h1 h2 h3 h ↦
    C.f192 h1 (fun i hi ab hab ↦ by have := (by decide : ∀ ab ∈ siteDr skipK, ab.2 ≤ 88) ab hab; omega) (A.ls.f192 h1 (fun i hi ab hab ↦ by have := h3 ab hab; omega) h)
  have g2 : ∀ {o v : Nat}, o + 8 ≤ 74480 → 88 ≤ o → (∀ ab ∈ stDirty, o + 8 ≤ ab.1 ∨ ab.2 ≤ o) → WordAt st.data.dmem (c.dc.base + BitVec.ofNat 64 o) 8 v → WordAt s2.data.dmem (c.dc.base + BitVec.ofNat 64 o) 8 v := fun {o v} h1 h2 h3 h ↦
    w2 h1 h2 (A.ls.word h1 (fun i hi ab hab ↦ by have := h3 ab hab; omega) h)
  have TW2 : TailWords c.dc X g (nGroups a) (toF x.s) (skipBin a d x.s) σ2 s2.data.dmem :=
    { evalC := eval_consts he J.free R2 hXo
      idxC := index_consts he J.free R2 hXo
      sAt := f2 (by decide) (by decide) (by decide) TW.sAt
      binAt := fun j hj ↦ f2 (by omega) (by omega) (fun ab hab ↦ by
        have := (by decide : ∀ ab ∈ stDirty, ab.2 ≤ 4944 ∨ 5328 ≤ ab.1) ab hab; omega) (TW.binAt j hj)
      gcapW := g2 (by decide) (by decide) (by decide) TW.gcapW
      gptrW := g2 (by decide) (by decide) (by decide) TW.gptrW
      gcap0 := TW.gcap0, gLive := (R2.blocks _ (hmR hgr)).1, gX := fun y hy ↦ hXr hgr hy }
  have hqb : (q, 128 * c.X.T) ∈ Ls := by simp [hLs]
  have hT0 : 1 ≤ c.X.T := by obtain ⟨_, _, _, _, _, _, h⟩ := hR.disp.pub.topo; exact h
  have hT57 : c.X.T < 2 ^ 57 := by
    have h := (R2.frame.2.2.1.2.2 _ (R2.blocks _ (hmL hqb)).1).2.2.2.1
    have h : 128 * c.X.T < 2 ^ 63 := Nat.lt_of_lt_of_le h (by decide)
    omega
  have hSp : S0 + 6760 ≤ c.dc.S := he.fits hfit
  refine (tail_run hp hpn hpp hSp L.malloc L.calloc L.free L.memset hmv L.memcpy hT0 hT57 E.pc hp2 hnd E.slots (w2 (by decide) (by decide) A.cap) (w2 (by decide) (by decide) A.bytes) (w2 (by decide) (by decide) A.ptr)
    (E.r12.trans A.r12) E.r13 TW2).mono fun s3 h3 ↦ h3.elim (fun h ↦ .inr (.inl h)) fun ⟨pc3, Z, σ3, T⟩ ↦ .inl ⟨pc3, Z, σ3, ?_⟩
  let G : BitVec 64 → Prop := fun y ↦ InRegions (Ls ++ [(g, 24 * nGroups a)]) y
  have hGX : ∀ y, Plain c.dc σ2 s2.data y ∧ ¬G y → OffG X g (24 * nGroups a) y := fun y h ↦
    ⟨⟨h.1, fun ⟨b, hb, hy⟩ ↦ h.2 ⟨b, List.mem_append_left _ hb, hy⟩⟩, fun hy ↦ h.2 ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hy⟩⟩
  have hpos : ∀ b ∈ σ2.live, b.2 ≠ 0 := fun b hb ↦ Nat.ne_of_gt (R2.frame.2.2.1.2.2 b hb).2.2.2.2.1
  have hself : ∀ {b : Region}, b.2 ≠ 0 → InRange b.1 b.2 b.1 := fun h ↦ by unfold InRange; simp; omega
  have hpb : ∀ {b}, b ∈ polyBlocks Q t e p → b ∈ rest := fun h ↦ List.mem_cons_of_mem _ h
  have hpl : ∀ b ∈ polyBlocks Q t e p, b ∈ σ3.live := fun b hb ↦ by
    have hb2 := (R2.blocks b (hmR (hpb hb))).1
    have h0 := hself (hpos b hb2)
    refine T.live b hb2 (fun h ↦ hdis b h b (hpb hb) _ h0 h0) fun h ↦ ?_
    have hap := (List.pairwise_cons.mp hpw.2.1).1 b hb
    have := hpos b hb2
    rw [h] at hap this
    unfold Apart at hap; simp only at hap this; omega
  have hZn : ∀ b ∈ polyBlocks Q t e p, (Z, 1944) ≠ b := fun b hb h ↦ by
    have h0 : InRange (Z, 1944).1 (Z, 1944).2 Z := hself (b := (Z, 1944)) (Nat.succ_ne_zero _)
    exact (T.zOff Z h0).1 (hXr (hpb hb) (h ▸ h0))
  have R3 : LRun c lines' ((Z, 1944) :: polyBlocks Q t e p) sp pf pv σ3 s3.data := by
    refine R2.plain (G := G) he (T.ls.sub hGX) T.threads (fun y ⟨b, hb, hy⟩ ↦ ⟨b, (List.mem_append.mp hb).elim hmL fun h ↦ by rw [List.mem_singleton.mp h]; exact hmR hgr, hy⟩) (fun b hb ↦ ?_)
      (fun b hb ↦ (T.back b hb).imp_right fun h y hy ↦ ⟨fun h' ↦ (h y hy).1 (hGX y h').1, (h y hy).2⟩) (fun b hb ↦ ?_) (List.pairwise_cons.mpr ⟨fun b hb ↦ live_apart T.ls.rt.2.1 T.zLive (hpl b hb) (hZn b hb), (List.pairwise_cons.mp hpw.2.1).2⟩)
    · by_cases h1 : b ∈ Ls
      · exact .inr ⟨hpos b hb, fun y hy ↦ ⟨b, List.mem_append_left _ h1, hy⟩⟩
      · by_cases h2 : b = (g, 24 * nGroups a)
        · exact .inr ⟨hpos b hb, fun y hy ↦ ⟨b, List.mem_append_right _ (List.mem_singleton.mpr h2), hy⟩⟩
        · exact .inl (T.live b hb h1 h2)
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨T.zLive, Nat.succ_pos _, .inr fun y hy ↦ ⟨fun h' ↦ (T.zOff y hy).1 (hGX y h').1, (T.zOff y hy).2⟩⟩
      · exact ⟨hpl b hb, (R2.blocks b (hmR (hpb hb))).2.1, .inl (hmR (hpb hb))⟩
  -- The frame and the blocks from `2425`.
  have F : Same (FrB m0 sumsR) st.data.dmem s3.data.dmem := Same.trans (LSt.sameFr (c := c) rfl A.ls (by decide)) (Same.trans (LSt.sameFr (c := c) rfl C (by decide)) (LSt.sameFr (c := c) rfl T.ls (by decide)))
  have hLS : ∀ y, LineB c lines y → c.X.Shared lines s1.data.dmem y := fun y hy ↦ Disp.shared_iff.mpr (.inr hy)
  have hm1 : ∀ {b}, b ∈ rest → b ∈ (q, 128 * c.X.T) :: rest := fun h ↦ List.mem_cons_of_mem _ h
  have B : Same (BlB (polyBlocks Q t e p)) st.data.dmem s3.data.dmem := fun y ⟨b, hb, hy⟩ ↦ by
    have hb' := hpb hb
    have h1 := (A.ls.keep y (hR.blockKeep he hb' hy)).1
    have h2 := (C.keep y ⟨hR1.blockKeep he (hm1 hb') hy, fun h ↦ (hR1.blOff b (hm1 hb') y hy).1 (hLS y h), fun h ↦ h.elim (fun h ↦ (hR1.blOff b (hm1 hb') y hy).1 (.inl h)) fun h ↦ hdis _ hqb b hb' y hy h⟩).1
    have h3 := (T.ls.keep y ⟨hXr hb' hy, fun h ↦ ?_⟩).1
    · exact h3.trans (h2.trans h1)
    · have hap := (List.pairwise_cons.mp hpw.2.1).1 b hb
      exact ProverX64V3Clmul.Runtime.not_inRange_of_apart hap (R2.blockReg he (hmR hgr)).2.2.1 (R2.blockReg he (hmR hb')).2.2.1 hy h
  have Bp : Same (BlB Q.blocks) st.data.dmem s3.data.dmem := B.mono fun y ⟨b, hb, hy⟩ ↦ ⟨b, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)), hy⟩
  have Xs : ∀ {R : List (Nat × Nat)}, subR R sumsR = true → Same (FrB m0 R) st.data.dmem s3.data.dmem := fun h ↦ F.mono fun _ hq ↦ hq.sub h
  have sv1 := saved_keep' he hR H.saved (G := fun _ ↦ False) (D := fun _ ↦ False) (A.ls.sub fun _ h ↦ h.1) fun _ h ↦ (h.elim id id).elim
  have sv2 := saved_keep' he hR1 sv1 C fun y hy ↦ .inl fun hs ↦ by
    rcases hy with hy | hy | hy
    · exact hR1.stackX y (.inl hs) (hLS y hy)
    · exact hR1.stackX y (.inl hs) (.inl hy)
    · exact (hR1.block_off he HA.slotsIn hy).1 hs
  have sv3 := saved_keep' he R2 sv2 (G := G) (D := fun _ ↦ False) (T.ls.sub fun y h ↦ hGX y ⟨h.1, h.2.1⟩) fun y hy ↦ .inl fun hs ↦ by
    rcases hy with ⟨b, hb, hy⟩ | hy
    · exact (R2.block_off he ((List.mem_append.mp hb).elim hmL fun h ↦ by rw [List.mem_singleton.mp h]; exact hmR hgr) hy).1 hs
    · exact hy
  have hwR : WordsR a m0 Q d x s3.data.dmem :=
    { packW := fwSame F (by decide) H.wordsV.packW
      limit := fwSame F (by decide) H.wordsV.limit
      point := H.wordsV.point.2.1.congr F (by decide) (by decide) (by decide)
      value := H.wordsV.value.congr F (by decide)
      kappa := H.wordsV.kappa.congr F (by decide) (by decide) (by decide)
      perPack := H.wordsV.perPack.congr Bp }
  have hsum : SumsE s3.data.dmem Z (ProverAsm.Model.KeccakGkr.Layer.skipSums (layerView a.witness) d a.claim x.s (ProverAsm.Model.KeccakGkr.Layer.binarySums a.claim (perPackOf a d) x.s)) := by
    have h := sums_model (skip_claim (V := V) (d := d) N.weights H.field.basis) (sumsAt_congr T.sums E.total)
    rw [show (toF x.s).toE = x.s from toE_toF _] at h
    rw [← skipSums_view N W]
    exact h
  exact fun hbp ↦
    { toCommon := Common.next H.toCommon R3 hbp T.ls.df sv3 (Xs (by decide)) Bp H.ground H.drive
      rsp := T.ls.rsp.trans (lf_eq c 0).symm
      rbx := T.rbx
      wordsR := hwR
      field := H.field.congr (Xs (by decide)) B (by simp [polyBlocks, fieldBlocks]) (by simp [polyBlocks, fieldBlocks])
      polysPtr := fwSame F (by decide) H.polysPtr
      polys := fun j hj ↦ skipWordsSame B (H.polys j hj) fun i hi ↦ by rw [add_add_ofNat]; exact blB_of (n := 38400) (by simp [polyBlocks]) (by omega)
      sums := hsum }

/-- **What the skip phase uses of the program and the C library**, besides `ProductLib` and `SkipLib`: its job's (`SkipJobLib`), and the other jobs in the program. -/
structure PhaseLib [Host] (c : LCall) (kJ kL S S' : Nat) : Prop where
  job : SkipJobLib c kJ kL S S'
  jobs : ∃ k1 k3 k4, Placed ProverPartClosure1.code k1 ∧ Placed ProverSumsClosure1.code k3 ∧ Placed ProverSumsClosure12.code k4

/-- **From the groups' weights to the ternary points' sums** (`2425` to `2952`), by both paths of the dispatch, or a refused allocation. `RBP` is as the cut asks by premise: the phase's stretches do not say that they keep it. -/
theorem groups_to_sums {Sc Sq Sm ku : Nat} (hp : Placed Row.layerCode k) (he : LEntry (a.call rt S m0)) (N : Nums (a.call rt S m0) P d) (J : JobFile (a.call rt S m0)) (W : WitM (a.call rt S m0) P V) (L : Lib (a.call rt S m0) S0)
    (L' : SkipLib (a.call rt S m0) P ku kn kp S0 Sc Sq Sm) (M : PhaseLib (a.call rt S m0) kJ kL Sj Sj') (hT : a.X.T < 2 ^ 56) (hpc : st.pc = Host.addrOf (k + 2425)) (H : GroupsCut rt S a d m0 lines Q t e p g x sp pf pv σc st.data) :
    Eventually (step1 Host.exe) (OutL k st fun s3 ↦ s3.pc = Host.addrOf (k + 2952) ∧
      ∃ lines' Z σ', reg s3.data .rbp = rspOf m0 - 8#64 → SumsCut rt S a d m0 lines' Q t e p Z x sp pf pv σ' s3.data) st := by
  have hK : SiteFit skipK := ⟨rfl, by decide, by decide +kernel, L'.vt⟩
  obtain ⟨k1, k3, k4, p1, p3, p4⟩ := M.jobs
  refine bindR (groups_head hp L he N J L'.vt W hT hpc H) fun s1 ⟨q, σ1, A⟩ _ ↦ ?_
  have HA := AtStart.site_at he N J hK W H A
  refine bindR ((skip_site hp he J hK M.job (H.start he N J L'.vt W hT) A HA).mono fun s h ↦ h.elim (fun h ↦ .inr (skip_stop p1 M.job.code p3 p4 h)) .inl) fun s2 ⟨σ2, lines', pl, tv, E⟩ _ ↦ ?_
  exact (merge_run hp he N J hK W L L'.polyEval L'.powers L'.memmove L'.evalFits H A E).mono fun s3 h ↦ h.imp_left fun ⟨pc, Z, σ3, h⟩ ↦ ⟨pc, lines', Z, σ3, h⟩

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.merge_run
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.groups_to_sums
