module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.ObjWalk

/-!
# What `prove_layer` keeps from the skip rounds to the table (x86-64)

`SkHeld`: the facts of `SkipCut` on memory that the code reads after `3676`. `Early`: the words that it reads only before. `NewHeld`: the `Round` that the code builds in between.
Each holds where the bytes that it speaks of are the same.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Bus
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Model.KeccakGkr.Stage (LayerState packLog)
open ProverAsm.Model.KeccakGkr.Callees (toF fieldOf basisAt)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverX64V3Clmul.KeccakGkr.Rows (LayerArgs lf)
open Round

@[expose] public section

/-- The facts of `SkipCut` that the code reads after `3676`. -/
structure SkHeld [Kraken.Labels] (a : LayerArgs) (d : Nat) (m0 : MachineData) (P : Ptrs2) (x : LayerState) (m : MachineData) : Prop where
  words0 : Words0 a m0 P.toPtrs1 m
  words1 : Words1 a m0 m
  words3 : Words3 a m0 P x m
  field : FieldOk a m0 P x.s m
  value : ElemAt m.dmem (lf m0 1888) (x.value a.claim)
  lenX : x.rs.length ≤ a.claim.point.length
  witness : FW m0 m 1112 (reg m0 .rdx).toNat
  nLog : WordAt m.dmem (lf m0 1392) 1 (packLog a.steps + 4)
  nRounds : FW m0 m 1104 2
  nRest : FW m0 m 1056 (a.claim.point.length - 5)
  restPtr : FW m0 m 1872 (a.pb.1 + 120#64).toNat
  list : (roundsOf a d).length = 2 ∧ Skip.WordsAt m.dmem P.rounds 2 fun i ↦ BitVec.ofNat 64 ((roundsOf a d).getD i 0)

/-- The frame's ranges of `SkHeld`. -/
abbrev skR : List (Nat × Nat) := words0R ++ words1R ++ words3R ++ fieldR ++ [(1888, 1912), (1112, 1120), (1392, 1393), (1104, 1112), (1056, 1064), (1872, 1880)]

/-- The words of `SkipCut` that the code reads only up to `3708`. -/
structure Early (m0 m : MachineData) : Prop where
  witness : FW m0 m 384 (reg m0 .rdx).toNat
  depth : FW m0 m 352 12
  scratch : FW m0 m 1824 (reg m0 .rcx).toNat

abbrev earlyR : List (Nat × Nat) := [(384, 392), (352, 360), (1824, 1832)]

/-- **The `Round` at `1136`, and the sum of the instance weights**, before the code has the buffer of the challenges. -/
structure NewHeld [Kraken.Labels] (a : LayerArgs) (m0 : MachineData) (P : Ptrs3) (s : E) (m : MachineData) : Prop where
  sums : FW m0 m 832 P.sums.toNat
  eval : FW m0 m 1136 72 ∧ FW m0 m 1144 P.eval.toNat
  split : FW m0 m 1160 14400 ∧ FW m0 m 1168 P.split.toNat
  consts : FW m0 m 1184 4800 ∧ FW m0 m 1192 P.consts.toNat
  ok : RoundOk a m0 P s m
  kappa : KarAt m.dmem (lf m0 1648) (lf m0 1840) (lf m0 1664) (kappaOf s) ∧ FW m0 m 1000 (toF (kappaOf s)).c2.toNat

abbrev newR : List (Nat × Nat) := [(832, 840), (1136, 1152), (1160, 1176), (1184, 1200)] ++ roundR ++ [(1648, 1680), (1840, 1856), (1000, 1008)]

end

public section

variable [Kraken.Labels] {a : LayerArgs} {d : Nat} {m0 m m' : MachineData} {P : Ptrs2} {x : LayerState}

/-- The facts of `SkipCut` on memory. -/
theorem SkHeld.of {rt : Runtime} {S : Nat} {lines : Nat → BitVec 64 × Nat} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σc : RtState} (h : SkipCut rt S a d m0 lines P x sp pf pv σc m) (hl : x.rs.length ≤ a.claim.point.length) :
    SkHeld a d m0 P x m ∧ Early m0 m :=
  ⟨⟨h.words0, h.words1, h.words3, h.field, h.value, hl, h.words2.witness.2, h.words2.nLog, h.words2.nRounds, h.words2.nRest, h.words2.restPtr, h.words2.list⟩, ⟨h.words2.witness.1, h.words2.depth, h.words2.scratch⟩⟩

theorem SkHeld.to (H : SkHeld a d m0 P x m) (hd : Same (FrB m0 skR) m.dmem m'.dmem) (ho : Same (BlB (P.blocks a.claim.point.length)) m.dmem m'.dmem) : SkHeld a d m0 P x m' := by
  have sf : ∀ {R : List (Nat × Nat)}, (∀ ab ∈ R, ab ∈ skR) → Same (FrB m0 R) m.dmem m'.dmem := fun hR q hq ↦ hd q (hq.mem hR)
  have blk : ∀ {p : BitVec 64} {n : Nat}, (p, n) ∈ P.blocks a.claim.point.length → Same (InRange p n) m.dmem m'.dmem := fun hp q hq ↦ ho q ⟨_, hp, hq⟩
  refine ⟨H.words0.congr (sf (by decide)), H.words1.congr (sf (by decide)), H.words3.congr H.lenX (sf (by decide)) (blk (by simp [Ptrs2.blocks])),
    H.field.congr (sf (by decide)) fun q ⟨b, hb, hq⟩ ↦ ho q ⟨b, ?_, hq⟩, H.value.congr hd (by decide), H.lenX, fwSame hd (by decide) H.witness, fwSame hd (by decide) H.nLog, fwSame hd (by decide) H.nRounds,
    fwSame hd (by decide) H.nRest, fwSame hd (by decide) H.restPtr, H.list.1, skipWordsSame (blk (p := P.rounds) (n := 16) (by simp [Ptrs2.blocks, Ptrs1.blocks])) H.list.2 fun i hi ↦ inRange_at hi⟩
  simp only [fieldBl, List.mem_cons, List.not_mem_nil, or_false] at hb
  simp only [Ptrs2.blocks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  tauto

omit [Kraken.Labels] in
theorem Early.to (H : Early m0 m) (hd : Same (FrB m0 earlyR) m.dmem m'.dmem) : Early m0 m' :=
  ⟨fwSame hd (by decide) H.witness, fwSame hd (by decide) H.depth, fwSame hd (by decide) H.scratch⟩

theorem NewHeld.to {P : Ptrs3} {s : E} (H : NewHeld a m0 P s m) (hd : Same (FrB m0 newR) m.dmem m'.dmem) (ho : Same (BlB (roundBl P)) m.dmem m'.dmem) : NewHeld a m0 P s m' :=
  ⟨fwSame hd (by decide) H.sums, ⟨fwSame hd (by decide) H.eval.1, fwSame hd (by decide) H.eval.2⟩, ⟨fwSame hd (by decide) H.split.1, fwSame hd (by decide) H.split.2⟩,
    ⟨fwSame hd (by decide) H.consts.1, fwSame hd (by decide) H.consts.2⟩, H.ok.congr (fun q hq ↦ hd q (hq.mem (by decide))) ho, H.kappa.1.congr hd (by decide), fwSame hd (by decide) H.kappa.2⟩

/-- **Across a stretch of the run.** -/
theorem SkHeld.eff {rt : Runtime} {S : Nat} {K : List Region} {W : List (Nat × Nat)} (H : SkHeld a d m0 P x m) (E : Eff (a.call rt S m0) K W m.dmem m'.dmem) (hW : offR skR W = true)
    (hK : ∀ b ∈ P.blocks a.claim.point.length, b ∈ K) : SkHeld a d m0 P x m' := H.to (E.fr hW) (E.bls hK)

theorem Early.eff {rt : Runtime} {S : Nat} {K : List Region} {W : List (Nat × Nat)} (H : Early m0 m) (E : Eff (a.call rt S m0) K W m.dmem m'.dmem) (hW : offR earlyR W = true) : Early m0 m' := H.to (E.fr hW)

theorem NewHeld.eff {P : Ptrs3} {s : E} {rt : Runtime} {S : Nat} {K : List Region} {W : List (Nat × Nat)} (H : NewHeld a m0 P s m) (E : Eff (a.call rt S m0) K W m.dmem m'.dmem) (hW : offR newR W = true)
    (hK : ∀ b ∈ roundBl P, b ∈ K) : NewHeld a m0 P s m' := H.to (E.fr hW) (E.bls hK)

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound
