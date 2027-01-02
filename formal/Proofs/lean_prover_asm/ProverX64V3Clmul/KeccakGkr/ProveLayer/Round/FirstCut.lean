module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.FirstModel
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Held
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.ZeroFacts
import ProverAsm.Heavy

/-!
# The state at the first table's dispatch (x86-64)

- `FirstL`: what the code from the dispatch to round `4` has of the state before it; `FirstL.congr`;
- `FirstCut`: the state at `5188`, before the test of `IN_TASK`.

The values of its registers and of its frame's words are true on the recorded runs (`cut-check`).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverAsm.Model.KeccakGkr.Stage (LayerState)
open ProverAsm.Model.KeccakGkr.Callees
open ProverAsm.Model.KeccakGkr.Power
open ProverX64V3Clmul.KeccakGkr.Prove (drive inRange_of_lt)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (lf LayerArgs)

@[expose] public section

/-- The tasks of a segment, and its groups. -/
abbrev firstTasks (a : LayerArgs) : Nat := ((firstL a).live + min (firstL a).m 4 - 1) / min (firstL a).m 4
abbrev firstGroups (a : LayerArgs) : Nat := (firstL a).m / min (firstL a).m 4

/-- The blocks that the code holds here: the tasks' weights `eb`, the products' powers `cw`, and those of a round but the list of the challenges that the table does not have yet, which the code does not have made. -/
abbrev firstBl (a : LayerArgs) (P : Ptrs3) (cw eb : BitVec 64) : List Region :=
  (eb, 24 * 2 ^ (firstPt a).length) :: (cw, 384) :: (P.toPtrs2.blocks a.claim.point.length ++ [(P.eval, 442368), (P.split, 115200), (P.consts, 38400)])

/-- **What the code from the first table's dispatch to round `4` has of the state before it.** -/
structure FirstL [Kraken.Labels] (a : LayerArgs) (m0 : MachineData) (P : Ptrs3) (x : LayerState) (padsW : Array WRow) (cw eb : BitVec 64) (m : MachineData) : Prop where
  words0 : Words0 a m0 P.toPtrs1 m
  words1 : Words1 a m0 m
  words3 : Words3 a m0 P.toPtrs2 x m
  /-- `Words4` but the list's two words. -/
  words4 : FW m0 m 832 P.sums.toNat ∧ (FW m0 m 1136 72 ∧ FW m0 m 1144 P.eval.toNat) ∧ (FW m0 m 1160 14400 ∧ FW m0 m 1168 P.split.toNat) ∧ FW m0 m 1184 4800 ∧ FW m0 m 1192 P.consts.toNat
  field : FieldOk a m0 P.toPtrs2 x.s m
  roundOk : RoundOk a m0 P x.s m
  kappa : KarAt m.dmem (lf m0 1648) (lf m0 1840) (lf m0 1664) (kappaOf x.s) ∧ FW m0 m 1000 (toF (kappaOf x.s)).c2.toNat
  value : ElemAt m.dmem (lf m0 1888) (x.value a.claim)
  lenX : x.rs.length = 4 ∧ 4 ≤ a.claim.point.length
  sizes : a.table.2 = 7200 * nRows a ∧ a.pads.2 = 9600
  /-- The layout, twice. -/
  layout : FW m0 m 1784 (firstL a).m ∧ FW m0 m 1792 (firstL a).live ∧ FW m0 m 1800 2
  layout' : FW m0 m 800 (firstL a).m ∧ FW m0 m 288 (firstL a).live ∧ FW m0 m 456 2
  powers : FW m0 m 432 cw.toNat
  scratch : FW m0 m 1824 (reg m0 .rcx).toNat
  nRest : FW m0 m 1056 (a.claim.point.length - 5)
  /-- The two halves of the scratch's table. -/
  halves : (FW m0 m 1040 (half a false).1.toNat ∧ FW m0 m 816 (half a false).2) ∧ FW m0 m 848 (half a true).1.toNat ∧ FW m0 m 656 (half a true).2
  pads : FW m0 m 464 a.pads.1.toNat ∧ FW m0 m 416 9600
  padRows : RowsAt m.dmem a.pads.1 padsW 2
  group : FW m0 m 1120 (min (firstL a).m 4)
  eq : FW m0 m 1248 (2 ^ (firstPt a).length) ∧ FW m0 m 1256 eb.toNat ∧ FW m0 m 1264 (2 ^ (firstPt a).length)
  eqs : ∀ b < 2 ^ (firstPt a).length, ElemAt m.dmem (eb + BitVec.ofNat 64 (24 * b)) ((passEq (firstL a) (a.claim.point.drop 5)).getD b 0)
  counts : FW m0 m 96 (firstTasks a) ∧ FW m0 m 160 (firstGroups a)

/-- The frame's ranges that it speaks of. -/
abbrev firstR : List (Nat × Nat) := words0R ++ words1R ++ words3R ++ fieldR ++ roundR ++ [(832, 840), (1136, 1152), (1160, 1176), (1184, 1200), (1648, 1680), (1840, 1856), (1000, 1008), (1888, 1912),
  (1784, 1808), (800, 808), (288, 296), (456, 464), (432, 440), (1824, 1832), (1056, 1064), (1040, 1048), (816, 824), (848, 856), (656, 664), (464, 472), (416, 424), (1120, 1128), (1248, 1272), (96, 104), (160, 168)]

/-- **Before the first table's dispatch** (`5188`): an empty slot of 640 bytes for each thread, the job's view of them at `11456`, the closure's environment, and the write's: `RowMaps`' matrices at `49856`, `maps` at `1464`.
The conditions hold together: `first_rows_two` in `LayerFirstTwo.lean`. -/
structure FirstCut [Kraken.Labels] (rt : Runtime) (S : Nat) (a : LayerArgs) (d : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs3) (x : LayerState) (padsW : Array WRow) (sp : Sponge)
    (pf : List UInt8) (pv : VecHdr) (σ : RtState) (cw eb sl : BitVec 64) (m : MachineData) : Prop where
  pt : Base (a.call rt S m0) lines ((sl, 640 * a.X.T) :: firstBl a P cw eb) sp pf pv σ 16 m
  keep : FirstL a m0 P x padsW cw eb m
  empty : ∀ w < a.X.T, WordAt m.dmem (sl + BitVec.ofNat 64 (640 * w)) 8 18446744073709551615
  view : FW m0 m 11456 sl.toNat ∧ FW m0 m 11464 1 ∧ FW m0 m 11472 a.X.T
  job : FW m0 m 1008 (lf m0 11456).toNat ∧ FW m0 m 1016 (lf m0 3008).toNat
  outer : FW m0 m 3008 (lf m0 1712).toNat ∧ FW m0 m 3024 (lf m0 1312).toNat ∧ FW m0 m 1712 (lf m0 1856).toNat ∧ FW m0 m 1720 (lf m0 1120).toNat
  caps : FW m0 m 1312 (lf m0 680).toNat ∧ FW m0 m 1320 (lf m0 1792).toNat ∧ FW m0 m 1328 (lf m0 1120).toNat ∧ FW m0 m 1336 (lf m0 1528).toNat ∧ FW m0 m 1344 a.pads.1.toNat ∧ FW m0 m 1352 9600 ∧
    FW m0 m 1360 (lf m0 1136).toNat ∧ FW m0 m 1368 (lf m0 1248).toNat ∧ FW m0 m 1376 (lf m0 1736).toNat ∧ FW m0 m 1384 (lf m0 1504).toNat
  tasks : FW m0 m 680 (firstTasks a) ∧ FW m0 m 1736 (firstGroups a)
  dstP : FW m0 m 1504 (half a false).1.toNat
  write : FW m0 m 1528 (lf m0 1032).toNat ∧ FW m0 m 1536 (lf m0 1088).toNat
  maps : FW m0 m 1856 (lf m0 1464).toNat ∧ BytesAt m.dmem (lf m0 1464) [1]
  rowMaps : FW m0 m 1032 (lf m0 49856).toNat ∧ ∀ t < 32, ∀ o < 24, ∀ i < 32, WordAt m.dmem (lf m0 49856 + BitVec.ofNat 64 (768 * t + 32 * o + i)) 1 (nibbleTable (firstMats x t o) i)
  /-- The layer's rounds and the witness, at `1088`. -/
  layer : FW m0 m 1104 2 ∧ FW m0 m 1112 (reg m0 .rdx).toNat ∧ (roundsOf a d).length = 2 ∧ Skip.WordsAt m.dmem P.rounds 2 fun i ↦ BitVec.ofNat 64 ((roundsOf a d).getD i 0)
  regs : reg m .r9 = BitVec.ofNat 64 a.X.T ∧ reg m .rdi = sl ∧ reg m .r8 = BitVec.ofNat 64 (640 * a.X.T) ∧ reg m .r12 = BitVec.ofNat 64 a.X.T ∧ reg m .r13 = 2#64 ∧ reg m .r15 = a.X.it
  /-- The padding rows are the model's, from any rows `padsIn` that the scratch had. -/
  padsOf : ∃ padsIn, (∀ i, Words (3 * keccakBits) (padsIn.getD i zeroRow)) ∧ padsW = firstPads a d x padsIn
  drive : drive (a.at_ d 4) a.sponge a.proof = some (x, sp, pf)

end

public section

variable {a : LayerArgs} {m0 m m' : MachineData} {P : Ptrs3} {x : LayerState} {padsW : Array WRow} {cw eb : BitVec 64}

/-- **The facts hold where the bytes they speak of are the same.** -/
theorem FirstL.congr [Kraken.Labels] (H : FirstL a m0 P x padsW cw eb m) (hd : Same (FrB m0 firstR) m.dmem m'.dmem) (ho : Same (BlB (firstBl a P cw eb)) m.dmem m'.dmem) (hp : Same (InRange a.pads.1 76800) m.dmem m'.dmem) :
    FirstL a m0 P x padsW cw eb m' := by
  have sf : ∀ {R : List (Nat × Nat)}, (∀ ab ∈ R, ab ∈ firstR) → Same (FrB m0 R) m.dmem m'.dmem := fun hR q hq ↦ hd q (hq.mem hR)
  have sb : ∀ {L : List Region}, (∀ b ∈ L, b ∈ firstBl a P cw eb) → Same (BlB L) m.dmem m'.dmem := fun hL q ⟨b, hb, hq⟩ ↦ ho q ⟨b, hL b hb, hq⟩
  have blk : ∀ {p : BitVec 64} {n : Nat}, (p, n) ∈ firstBl a P cw eb → Same (InRange p n) m.dmem m'.dmem := fun hp q hq ↦ ho q ⟨_, hp, hq⟩
  have t : ∀ {o v : Nat}, inR firstR o 8 = true → FW m0 m o v → FW m0 m' o v := fun h1 h2 ↦ fwSame hd h1 h2
  obtain ⟨w1, ⟨w2, w3⟩, ⟨w4, w5⟩, w6, w7⟩ := H.words4
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := H.halves
  exact {
    words0 := H.words0.congr (sf (by decide)), words1 := H.words1.congr (sf (by decide))
    words3 := H.words3.congr (by have := H.lenX; omega) (sf (by decide)) (blk (by simp [Ptrs2.blocks]))
    words4 := ⟨t (by decide) w1, ⟨t (by decide) w2, t (by decide) w3⟩, ⟨t (by decide) w4, t (by decide) w5⟩, t (by decide) w6, t (by decide) w7⟩
    field := H.field.congr (sf (by decide)) (sb fun b hb ↦ by
      simp only [fieldBl, List.mem_cons, List.not_mem_nil, or_false] at hb
      simp only [Ptrs2.blocks, Ptrs1.blocks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      tauto)
    roundOk := H.roundOk.congr (sf (by decide)) (sb fun b hb ↦ by
      simp only [roundBl, List.mem_cons, List.not_mem_nil, or_false] at hb
      simp only [Ptrs2.blocks, Ptrs1.blocks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      tauto)
    kappa := ⟨H.kappa.1.congr hd (by decide), t (by decide) H.kappa.2⟩, value := H.value.congr hd (by decide), lenX := H.lenX, sizes := H.sizes
    layout := ⟨t (by decide) H.layout.1, t (by decide) H.layout.2.1, t (by decide) H.layout.2.2⟩
    layout' := ⟨t (by decide) H.layout'.1, t (by decide) H.layout'.2.1, t (by decide) H.layout'.2.2⟩
    powers := t (by decide) H.powers, scratch := t (by decide) H.scratch, nRest := t (by decide) H.nRest
    halves := ⟨⟨t (by decide) h1, t (by decide) h2⟩, t (by decide) h3, t (by decide) h4⟩
    pads := ⟨t (by decide) H.pads.1, t (by decide) H.pads.2⟩
    padRows := fun z hz ↦ ⟨(H.padRows z hz).1, fun w hw ↦ wordSame hp ((H.padRows z hz).2 w hw) fun u hu ↦ by
      rw [Prove.add_add_ofNat, Prove.add_add_ofNat]; exact inRange_of_lt _ (by omega)⟩
    group := t (by decide) H.group
    eq := ⟨t (by decide) H.eq.1, t (by decide) H.eq.2.1, t (by decide) H.eq.2.2⟩
    eqs := elemsSame (blk (List.mem_cons_self ..)) H.eqs fun u hu ↦ inRange_of_lt _ hu
    counts := ⟨t (by decide) H.counts.1, t (by decide) H.counts.2⟩ }

end

#guard_axioms FirstL.congr

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
