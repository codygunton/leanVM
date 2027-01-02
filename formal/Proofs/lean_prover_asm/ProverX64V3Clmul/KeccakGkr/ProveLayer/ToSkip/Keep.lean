module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Kit
import ProverAsm.Heavy

/-!
# What the places of the stretch keep (x86-64)

Each part of the states in `Cuts` holds in every memory with the same bytes in its ranges of the frame (`…R`) and in its blocks. `ElemAt.words`, `ElemAt.of_words`: an element of the frame as three words.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverAsm.Model.KeccakGkr.Stage (LayerState)
open ProverAsm.Model.KeccakGkr.Callees (toF)
open ProverX64V3Clmul.KeccakGkr.Prove (add_add_ofNat drive)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (LayerArgs lf)

@[expose] public section

abbrev words2R : List (Nat × Nat) := [(384, 392), (1112, 1120), (352, 360), (1392, 1393), (1824, 1832), (1104, 1112), (1056, 1064), (1872, 1880)]

/-- The ranges that every place of the stretch has. -/
abbrev commonR : List (Nat × Nat) := [(1968, 1976), (592, 608), (1072, 1080), (320, 328), (1088, 1104), (24, 32), (152, 160), (560, 568), (384, 392), (1112, 1120), (352, 360), (1392, 1393), (1824, 1832),
  (1104, 1112), (1056, 1064), (1872, 1880)]

/-- The words of a product by `s`. -/
abbrev pointR : List (Nat × Nat) := [(32, 48), (64, 80), (160, 176), (1416, 1432), (992, 1000), (3008, 3032)]

/-- The ranges of `WordsV`. -/
abbrev wordsVR : List (Nat × Nat) := (8, 16) :: (640, 648) :: (1888, 1912) :: (1648, 1664) :: (1000, 1008) :: pointR

/-- The ranges of `WordsR`. -/
abbrev wordsRR : List (Nat × Nat) := [(8, 16), (640, 648), (1416, 1432), (992, 1000), (1888, 1912), (1648, 1664), (1000, 1008)]

end

public section

section
variable {d : DataMem}

theorem kf_word {p v : BitVec 64} : KeccakF.WordAt d p v ↔ WordAt d p 8 v.toNat := by
  refine ⟨ProverX64V3Clmul.Trace.wordAt_of_bytesAt, fun h i hi ↦ ?_⟩
  have hi' : i < 8 := by simpa using hi
  rw [h.byte hi', List.getElem_map, List.getElem_range]
  refine congrArg some ?_
  show _ = UInt8.ofNat (v.toNat / 2 ^ (8 * i))
  rw [show (256 : Nat) ^ i = 2 ^ (8 * i) by rw [Nat.pow_mul]]

/-- **An element as three words.** -/
theorem elem_words {p : BitVec 64} {x : E} :
    ElemAt d p x ↔ WordAt d p 8 (toF x).c0.toNat ∧ WordAt d (p + 8#64) 8 (toF x).c1.toNat ∧ WordAt d (p + 16#64) 8 (toF x).c2.toNat := by
  show KeccakF.WordAt _ _ _ ∧ KeccakF.WordAt _ _ _ ∧ KeccakF.WordAt _ _ _ ↔ _
  rw [kf_word, kf_word, kf_word]

/-- An element of the frame as three of its words, by the kit's offsets. -/
theorem elem_frame {b : BitVec 64} {o : Nat} {x : E} : ElemAt d (b + BitVec.ofNat 64 o) x ↔
    WordAt d (b + BitVec.ofNat 64 o) 8 (toF x).c0.toNat ∧ WordAt d (b + BitVec.ofNat 64 (o + 8)) 8 (toF x).c1.toNat ∧ WordAt d (b + BitVec.ofNat 64 (o + 16)) 8 (toF x).c2.toNat := by
  rw [elem_words, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat, add_add_ofNat]

end

variable {m0 m m' : MachineData} {d d' : DataMem} {R : List (Nat × Nat)} {a : LayerArgs}

theorem Words2.congr {P : Ptrs1} {dd : Nat} (h : Words2 a dd m0 P m) (hd : Same (FrB m0 words2R) m.dmem m'.dmem) (hp : Same (BlB P.blocks) m.dmem m'.dmem) : Words2 a dd m0 P m' where
  witness := ⟨fwSame hd (by decide) h.witness.1, fwSame hd (by decide) h.witness.2⟩
  depth := fwSame hd (by decide) h.depth
  nLog := fwSame hd (by decide) h.nLog
  scratch := fwSame hd (by decide) h.scratch
  nRounds := fwSame hd (by decide) h.nRounds
  nRest := fwSame hd (by decide) h.nRest
  restPtr := fwSame hd (by decide) h.restPtr
  list := ⟨h.list.1, skipWordsSame hp h.list.2 fun _ hi ↦ blB_of (n := 16) (by simp [Ptrs1.blocks]) (by omega)⟩

/-- **The common part in the next state.** -/
theorem Common.next [Kraken.Labels] {rt : Runtime} {S d1 r r' : Nat} {lines lines' : Nat → BitVec 64 × Nat} {P : Ptrs1} {bl bl' : List Region} {x x' : LayerState} {sp sp' : Sponge} {pf pf' : List UInt8} {pv pv' : VecHdr}
    {σc σ' : RtState} (h : Common rt S a d1 r m0 lines P bl x sp pf pv σc m) (hr : LRun (a.call rt S m0) lines' bl' sp' pf' pv' σ' m') (hb : reg m' .rbp = rspOf m0 - 8#64) (hdf : m'.df = false)
    (hs : ProverAsm.Contract.Prove.Cut.Saved (ProverAsm.Contract.Bus.Rows.rbpSlots m0) m0 m'.dmem) (hd : Same (FrB m0 commonR) m.dmem m'.dmem) (hp : Same (BlB P.blocks) m.dmem m'.dmem) (hg : sp'.ground = none)
    (hv : Prove.drive (a.at_ d1 r') a.sponge a.proof = some (x', sp', pf')) : Common rt S a d1 r' m0 lines' P bl' x' sp' pf' pv' σ' m' :=
  ⟨hr, hb, hdf, hs, h.words0.congr (hd.mono fun _ h ↦ h.sub (by decide)), h.words1.congr (hd.mono fun _ h ↦ h.sub (by decide)),
    Words2.congr h.words2 (hd.mono fun _ h ↦ h.sub (by decide)) hp, hg, hv⟩

theorem LowAt.congr (hd : Same (FrB m0 R) d d') {o : Nat} {x : E} (ho : inR R o 8 = true) (ho' : inR R (o + 8) 8 = true) (h : LowAt d (lf m0 o) x) : LowAt d' (lf m0 o) x :=
  ⟨fwSame hd ho h.1, wordSame8 hd ho' h.2⟩

theorem PerPackAt.congr {P : Ptrs1} {dd : Nat} (h : PerPackAt a dd P d) (hp : Same (BlB P.blocks) d d') : PerPackAt a dd P d' := fun q hq ↦ elemsSame hp (h q hq) fun i hi ↦ by
  rw [add_add_ofNat]
  exact blB_of (n := 36096) (by simp [Ptrs1.blocks]) (by omega)

theorem elemsFrame (hd : Same (FrB m0 R) d d') {o n : Nat} {f : Nat → E} (ho : inR R o (24 * n) = true) (h : ElemsAt d (lf m0 o) n f) : ElemsAt d' (lf m0 o) n f :=
  elemsSame hd h fun i hi ↦ by rw [lf_add]; exact inR_byte ho hi

theorem PointWords.congr {s : E} (h : PointWords m0 s d) (hd : Same (FrB m0 pointR) d d') : PointWords m0 s d' :=
  ⟨h.1.congr hd (by decide), h.2.1.congr hd (by decide) (by decide) (by decide), h.2.2.congr hd (by decide)⟩

theorem WordsV.congr {P : Ptrs1} {dd : Nat} {x : LayerState} (h : WordsV a m0 P dd x d) (hd : Same (FrB m0 wordsVR) d d') (hp : Same (BlB P.blocks) d d') : WordsV a m0 P dd x d' where
  packW := fwSame hd (by decide) h.packW
  limit := fwSame hd (by decide) h.limit
  point := h.point.congr (hd.mono fun _ h ↦ h.sub (by decide))
  value := h.value.congr hd (by decide)
  kappa := h.kappa.congr hd (by decide) (by decide) (by decide)
  perPack := h.perPack.congr hp

theorem WordsR.congr {P : Ptrs1} {dd : Nat} {x : LayerState} (h : WordsR a m0 P dd x d) (hd : Same (FrB m0 wordsRR) d d') (hp : Same (BlB P.blocks) d d') : WordsR a m0 P dd x d' where
  packW := fwSame hd (by decide) h.packW
  limit := fwSame hd (by decide) h.limit
  point := h.point.congr hd (by decide) (by decide) (by decide)
  value := h.value.congr hd (by decide)
  kappa := h.kappa.congr hd (by decide) (by decide) (by decide)
  perPack := h.perPack.congr hp

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Common.next
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.WordsV.congr
