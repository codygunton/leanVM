import ProverX64V3Clmul.Runtime.Witness.Joint.States.LayerRoundTwo
import ProverAsm.Witness.Layout
import ProverAsm.Heavy

/-!
# A state at the first table's dispatch of `prove_layer`, with two threads

- `at_plays`: the specification's prover of a layer comes to an end after any number of rounds;
- `first_cut_at`: a state that meets `FirstCut` (directive `5188`) for the call of `layer_entry_at`: the sponge, the proof's bytes and the layer's state are those that the specification's prover has after four rounds,
  and the field's tables, the evaluations, the split weights, the constants and the row maps are the model's at its point;
- `first_rows_two`: on one host, with a ready pool of two threads, all premises of `ProveLayer.Round.first_to_last` hold at such a state, for each layer.

The state is built (`Good.step`): no run is shown to reach it. Nothing uses where the library's code is.
-/

namespace ProverAsm.Witness.LayerTwo

open NativeRustcX64 hiding rcAddr
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Prover.KeccakGkr ProverAsm.Statement
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Runtime.LibcWitness (wrt)
open ProverAsm.Runtime.LibcWitness.Two (End)
open ProverAsm.Statement.TranscriptTier (PsHeap VecHdr psSize InRegions Region ProverStateAt)
open ProverAsm.Statement.Transcript (observed sampled StateBytes)
open ProverAsm.Witness.TwoState ProverAsm.Witness.WarmProve ProverAsm.Witness.EntryProve ProverAsm.Witness.KeccakValues ProverAsm.Witness.ImageWindows
open ProverX64V3Clmul.Runtime.Witness.Joint (Put blocksAt nexts)
open ProverX64V3Clmul.KeccakGkr.Prove (drive drive_bind)
open ProverAsm.Model.KeccakGkr.Stage (LayerState layerAt packRounds layerSent packLog layerView)
open ProverAsm.Model.KeccakGkr.Callees ProverAsm.Model.KeccakGkr.Power
open ProverAsm.Model.KeccakGkr.Clmul (PolyEval.new)
open ProverX64V3Clmul.KeccakGkr.ProveLayer
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Row (lf LayerArgs rbpSlots)
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Round (firstL firstPt firstPads firstMats firstTasks firstGroups passEq FirstL FirstCut firstBl)
open ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip (LinkedAt)

/-! ## The specification's prover comes to an end -/

/-- From each sponge with room the script comes to an end, and leaves such a sponge. -/
def Plays {α : Type} (S : Script α) : Prop :=
  ∀ (sp : Sponge) (pf : List UInt8), sp.pending.length ≤ 4 → ∃ x sp' pf', drive S sp pf = some (x, sp', pf') ∧ sp'.pending.length ≤ 4

theorem Plays.ret {α : Type} (x : α) : Plays (.ret x) := fun sp pf h ↦ ⟨x, sp, pf, rfl, h⟩

theorem Plays.bind {α β : Type} {S : Script α} {k : α → Script β} (h : Plays S) (h' : ∀ x, Plays (k x)) : Plays (S.bind k) := fun sp pf h0 ↦ by
  obtain ⟨x, sp1, pf1, e, h1⟩ := h sp pf h0
  obtain ⟨y, sp2, pf2, e', h2⟩ := h' x sp1 pf1 h1
  exact ⟨y, sp2, pf2, by rw [drive_bind, e]; exact e', h2⟩

theorem observed_le {s : Sponge} (h : s.pending.length ≤ 4) (x : E) : (observed s x).pending.length ≤ 4 := by
  by_cases h4 : s.pending.length = 4
  · simp [observed, absorb, rateScalars, h4, duplex, Id.run, keccakF1600, pure, bind]
  · rw [ProverAsm.Transcript.X64Tier.AddRoot.observed_length (by omega)]
    omega

theorem sampled_le {s : Sponge} (h : s.pending.length ≤ 4) : (sampled s).2.pending.length ≤ 4 := by
  cases hg : s.ground <;> simp [sampled, squeeze, hg, duplex, h, Id.run, pure, bind]

theorem Plays.sample {α : Type} {k : E → Script α} (h : ∀ x, Plays (k x)) : Plays (.sample k) := fun _ pf h0 ↦ h _ _ pf (sampled_le h0)

theorem Plays.sendList : ∀ xs : List E, Plays (Script.sendList xs)
  | [] => .ret ()
  | x :: xs => fun _ _ h0 ↦ Plays.sendList xs _ _ (observed_le h0 x)

theorem Plays.sumcheck {σ : Type} (round : σ → List E) (fold : σ → E → σ) : ∀ (ms : List (Option E)) (st : σ), Plays (sumcheckBy round fold ms st)
  | [], st => .ret ([], st)
  | _ :: ms, st => (Plays.sendList _).bind fun _ ↦ (Plays.sample fun c ↦ .ret c).bind fun c ↦ (Plays.sumcheck round fold ms (fold st c)).bind fun _ ↦ .ret _

theorem at_plays (a : LayerArgs) (d r : Nat) : Plays (a.at_ d r) :=
  (Plays.sendList _).bind fun _ ↦ (Plays.sample fun c ↦ .ret c).bind fun _ ↦ (Plays.sumcheck _ _ _ _).bind fun _ ↦ .ret _

theorem sumcheck_len {σ : Type} (round : σ → List E) (fold : σ → E → σ) : ∀ (ms : List (Option E)) (st : σ) {sp sp' : Sponge} {pf pf' : List UInt8} {x : List E × σ},
    drive (sumcheckBy round fold ms st) sp pf = some (x, sp', pf') → x.1.length = ms.length
  | [], _, _, _, _, _, _, h => by cases h; rfl
  | m :: ms, st, sp, sp', pf, pf', x, h => by
    simp only [sumcheckBy, drive_bind] at h
    obtain ⟨⟨_, sp1, pf1⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨c, sp2, pf2⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨y, sp3, pf3⟩, hy, h⟩ := Option.bind_eq_some_iff.1 h
    have := sumcheck_len round fold ms _ hy
    cases h
    exact congrArg (· + 1) this

/-- After `r` rounds the layer's state has `r` challenges, and its point has a basis. -/
theorem at_len {a : LayerArgs} {d r : Nat} {x : LayerState} {sp : Sponge} {pf : List UInt8} (h : drive (a.at_ d r) a.sponge a.proof = some (x, sp, pf)) (hr : r ≤ a.claim.point.length) : x.rs.length = r := by
  simp only [LayerArgs.at_, layerAt, drive_bind] at h
  obtain ⟨⟨_, sp1, pf1⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨t, sp2, pf2⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨y, sp3, pf3⟩, hy, h⟩ := Option.bind_eq_some_iff.1 h
  have := sumcheck_len _ _ _ _ hy
  cases h
  rw [List.length_map, List.length_take] at this
  show y.1.length = r
  omega

/-! ## The places -/

/-- The sizes of the heap blocks that the code holds at `5188`, the slots, and the proof's. -/
def sizesF : List Nat := [48, 384, 16, 768, 36096, 147456, 147456, 38400, 24, 144, 442368, 115200, 38400, 1280, 65536]

abbrev ebA : BitVec 64 := 0x10054C40
abbrev cwA : BitVec 64 := 0x10054C80
abbrev slA : BitVec 64 := 0x10140D80
abbrev prA : BitVec 64 := 0x10141290

/-- The blocks' addresses. -/
def ptrsA : Ptrs3 :=
  { rounds := 0x10054E10, packW := 0x10054E30, perPack := 0x10055140, basis := 0x1005DE50, toField := 0x10081E60, polys := 0x100A5E70, sums := 0x100AF480, point := 0x100AF4B0, bound := 0, eval := 0x100AF550,
    split := 0x1011B560, consts := 0x10137770 }

/-- The blocks. -/
def blocksF : List (BitVec 64 × Nat) :=
  [(ebA, 48), (cwA, 384), (ptrsA.rounds, 16), (ptrsA.packW, 768), (ptrsA.perPack, 36096), (ptrsA.basis, 147456), (ptrsA.toField, 147456), (ptrsA.polys, 38400), (ptrsA.sums, 24), (ptrsA.point, 144), (ptrsA.eval, 442368),
    (ptrsA.split, 115200), (ptrsA.consts, 38400), (slA, 1280), (prA, 65536)]

theorem blocksF_at : blocksAt (nexts 0x10000510 sizes) sizesF = blocksF := by decide +kernel

/-- RSP in the body. -/
abbrev lA : BitVec 64 := 0x20FEDCE0

/-- The modulus and Barrett's constant at a point. -/
def fieldW (s : E) : PowerField := fieldOf (basisAt s) s

/-- **The frame's words**: word `k` is at `8 * k` from RSP. -/
def frW [Kraken.Labels] (a : LayerArgs) (m0 : MachineData) (x : LayerState) (k : Nat) : BitVec 64 :=
  match k with
  | 1 => ptrsA.packW
  | 3 => a.X.it
  | 12 => 1
  | 19 => 6
  | 20 => 1
  | 36 => 2
  | 39 => 1
  | 40 => 1600
  | 43 => ptrsA.polys
  | 52 => 9600
  | 54 => cwA
  | 57 => 2
  | 58 => a.pads.1
  | 70 => a.pb.1
  | 74 => reg m0 .rsi
  | 75 => ptrsA.perPack
  | 82 => 9600
  | 85 => 1
  | 100 => 2
  | 102 => 19200
  | 104 => ptrsA.sums
  | 106 => (half a true).1
  | 124 => (toF x.s).c2
  | 125 => (toF (kappaOf x.s)).c2
  | 126 => lf m0 11456
  | 127 => lf m0 3008
  | 129 => lf m0 49856
  | 130 => (half a false).1
  | 132 => 1
  | 134 => a.wb.1
  | 136 => 2
  | 137 => ptrsA.rounds
  | 138 => 2
  | 139 => reg m0 .rdx
  | 140 => 2
  | 142 => 72
  | 143 => ptrsA.eval
  | 144 => 72
  | 145 => 14400
  | 146 => ptrsA.split
  | 147 => 14400
  | 148 => 4800
  | 149 => ptrsA.consts
  | 150 => 4800
  | 151 => lf m0 1552
  | 156 => 2
  | 157 => ebA
  | 158 => 2
  | 164 => lf m0 680
  | 165 => lf m0 1792
  | 166 => lf m0 1120
  | 167 => lf m0 1528
  | 168 => a.pads.1
  | 169 => 9600
  | 170 => lf m0 1136
  | 171 => lf m0 1248
  | 172 => lf m0 1736
  | 173 => lf m0 1504
  | 177 => (toF x.s).c0
  | 178 => (toF x.s).c1
  | 179 => 6
  | 180 => ptrsA.point
  | 181 => 4
  | 183 => 1
  | 188 => (half a false).1
  | 191 => lf m0 1032
  | 192 => lf m0 1088
  | 194 => 24
  | 195 => ptrsA.basis
  | 196 => 24
  | 197 => 24
  | 198 => ptrsA.toField
  | 199 => 24
  | 200 => BitVec.ofNat 64 ((fieldW x.s).modulus 0)
  | 201 => BitVec.ofNat 64 ((fieldW x.s).modulus 1)
  | 202 => BitVec.ofNat 64 ((fieldW x.s).modulus 2)
  | 205 => BitVec.ofNat 64 ((fieldW x.s).barrett 2)
  | 206 => (toF (kappaOf x.s)).c0
  | 207 => (toF (kappaOf x.s)).c1
  | 208 => (toF (kappaOf x.s)).c0 ^^^ (toF (kappaOf x.s)).c2
  | 209 => (toF (kappaOf x.s)).c1 ^^^ (toF (kappaOf x.s)).c2
  | 214 => lf m0 1856
  | 215 => lf m0 1120
  | 217 => 1
  | 223 => 2
  | 224 => 2
  | 225 => 2
  | 228 => reg m0 .rcx
  | 230 => (toF (kappaOf x.s)).c2
  | 231 => (toF (kappaOf x.s)).c0 ^^^ (toF (kappaOf x.s)).c1
  | 232 => lf m0 1464
  | 236 => (toF (x.value a.claim)).c0
  | 237 => (toF (x.value a.claim)).c1
  | 238 => (toF (x.value a.claim)).c2
  | 246 => reg m0 .rdi
  | 376 => lf m0 1712
  | 378 => lf m0 1312
  | 1432 => slA
  | 1433 => 1
  | 1434 => 2
  | _ => 0

/-- **The words that the state has more than the entry's**: the frame with the row maps and the saved registers; the transcript and its proof; what the blocks hold. -/
def wordsF [Kraken.Labels] (a : LayerArgs) (d : Nat) (m0 : MachineData) (x : LayerState) (st pf : List UInt8) : List Put :=
  [wput lA 6232 (fun k ↦ (frW a m0 x k).toNat), (lA + 49856#64, 24576, fun i ↦ UInt8.ofNat (nibbleTable (firstMats x (i / 768) (i % 768 / 32)) (i % 32))),
    wput 0x20FFFFD8 6 (fun k ↦ (reg m0 ([.rbx, .r12, .r13, .r14, .r15, .rbp].getD k .rbx)).toNat), (sA, 240, fun i ↦ st.getD i 0), lput (sA + 240#64) [65536, prA.toNat, pf.length, 0, 8, 0],
    (prA, 65536, fun i ↦ pf.getD i 0), wput ebA (3 * 2) (limbs ((List.range 2).map fun i ↦ (passEq (firstL a) (a.claim.point.drop 5)).getD i 0)), wput ptrsA.rounds 2 (fun k ↦ (BitVec.ofNat 64 ((roundsOf a d).getD k 0)).toNat),
    wput ptrsA.basis 18432 (fun n ↦ (basisAt x.s (n / 768) (n % 768 / 3) (n % 3)).toNat), wput ptrsA.toField (3 * 6144) (limbs ((List.range 6144).map fun i ↦ PolyEval.new x.s 24 (i / 256) (i % 256))),
    wput ptrsA.polys 4800 (fun n ↦ ((weightPolys (basisAt x.s) a.claim).getD (n / 3) (fun _ ↦ 0) (n % 3)).toNat), wput ptrsA.point (3 * 4) (limbs ((List.range 4).map fun i ↦ x.rs.getD i 0)),
    wput ptrsA.eval (3 * 18432) (limbs ((List.range 18432).map fun i ↦ PolyEval.new x.s 72 (i / 256) (i % 256))),
    wput ptrsA.split 14400 (fieldW x.s |>.splitRow (rowWords (basisAt x.s) fun j ↦ (roundData a x.s).weights.getD j 0) keccakBits), wput ptrsA.consts 4800 (rowWords (basisAt x.s) (roundData a x.s).constant),
    wput slA 160 (fun k ↦ if k % 80 = 0 then 18446744073709551615 else 0)]

/-- Their places. -/
def placesF : List (BitVec 64 × Nat) :=
  [(lA, 49856), (lA + 49856#64, 24576), (0x20FFFFD8, 48), (sA, 240), (sA + 240#64, 48), (prA, 65536), (ebA, 48), (ptrsA.rounds, 16), (ptrsA.basis, 147456), (ptrsA.toField, 147456), (ptrsA.polys, 38400), (ptrsA.point, 96),
    (ptrsA.eval, 442368), (ptrsA.split, 115200), (ptrsA.consts, 38400), (slA, 1280)]

theorem wordsF_places [Kraken.Labels] (a : LayerArgs) (d : Nat) (m0 : MachineData) (x : LayerState) (st pf : List UInt8) : (wordsF a d m0 x st pf).map (fun e ↦ (e.1, e.2.1)) = placesF := rfl

theorem placesF_room : ∀ r ∈ placesF, Room blocksF r := by unfold Room; decide +kernel

theorem placesF_apart : placesF.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 := by unfold Apart; decide +kernel

theorem blocksF_apart : blocksF.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 := by unfold Apart; decide +kernel

/-- Each place is in the stack, the transcript or a block. -/
theorem placesF_cls : ∀ r ∈ placesF, (lA.toNat ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x21000008) ∨ (sA.toNat ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ sA.toNat + 288) ∨ ∃ b ∈ blocksF, b.1.toNat ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ b.1.toNat + b.2 := by
  decide +kernel

/-- The state's registers, and the memory `d`. -/
def mF [Kraken.Labels] (C : Label → Nat) (d : DataMem) : MachineData where
  regs := { rsp := .ofBitVec lA, rbp := .ofBitVec 0x21000000, r9 := 2, rdi := .ofBitVec slA, r8 := 1280, r12 := 2, r13 := 2, r15 := .ofBitVec (XG C).it }
  dmem := d

/-! ## What the words say -/

section
variable {d : DataMem} {es : List Put}

/-- **Elements** in memory. -/
theorem elems_put (hw : Words d es) {a : BitVec 64} {n : Nat} {f : Nat → E} (he : wput a (3 * n) (limbs ((List.range n).map f)) ∈ es) : ElemsAt d a n f := fun i hi ↦ by
  have w : ∀ j < 3, WordAt d (a + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 (8 * j)) 8 (limbs ((List.range n).map f) (3 * i + j)) := fun j hj ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact put_word hw he (by omega) (limbs_lt _ _) (by omega)
  have g : ((List.range n).map f).getD i 0 = f i := by rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl
  have e : ∀ j < 3, limbs ((List.range n).map f) (3 * i + j) = (if j = 0 then (f i).c0 else if j = 1 then (f i).c1 else (f i).c2).lane.toNat := fun j hj ↦ by
    unfold limbs
    rw [show (3 * i + j) / 3 = i by omega, show (3 * i + j) % 3 = j by omega, g]
  have h0 := w 0 (by decide)
  have h1 := w 1 (by decide)
  have h2 := w 2 (by decide)
  rw [e 0 (by decide), show a + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 (8 * 0) = a + BitVec.ofNat 64 (24 * i) from BitVec.add_zero _] at h0
  rw [e 1 (by decide)] at h1
  rw [e 2 (by decide)] at h2
  exact ⟨Round.word_kw h0, Round.word_kw h1, Round.word_kw h2⟩

/-- **Words** in memory. -/
theorem words_at (hw : Words d es) {a : BitVec 64} {n : Nat} {f : Nat → Nat} (he : wput a n f ∈ es) (hf : ∀ k < n, f k < 2 ^ 64) : ∀ k < n, WordAt d (a + BitVec.ofNat 64 (8 * k)) 8 (f k) :=
  fun k hk ↦ put_word hw he hk (hf k hk) rfl

end

theorem split_words {s : E} (hb : (ProverAsm.Model.KeccakGkr.Clmul.PowerBasis.new (toF s)).isSome) (f : Nat → E) : ∀ k < 14400, (fieldW s).splitRow (rowWords (basisAt s) f) keccakBits k < 2 ^ 64 := fun k hk ↦ by
  have hv : (fieldW s).Valid s := valid_fieldOf (basisAt_spec hb)
  have hk9 : k < 9 * keccakBits := hk
  unfold PowerField.splitRow
  rw [ite_eq_left hk9]
  have hj : k % (3 * keccakBits) % keccakBits < keccakBits := Nat.mod_lt _ (by decide)
  have hc : ProverAsm.Model.KeccakGkr.Power.Words 3 (get (rowWords (basisAt s) f) keccakBits (k % (3 * keccakBits) % keccakBits)) := words_get hj (words_rowWords _ _)
  have h4 : ∀ {c : Nat → Nat}, ProverAsm.Model.KeccakGkr.Power.Words 3 c → ProverAsm.Model.KeccakGkr.Power.Words 4 (words4 0 (c 0) (c 1) (c 2)) := fun h i hi ↦ by
    match i, hi with
    | 0, _ => exact Nat.two_pow_pos 64
    | 1, _ => exact h 0 (by decide)
    | 2, _ => exact h 1 (by decide)
    | 3, _ => exact h 2 (by decide)
  have h1 := PowerField.words_reduce4 hv (h4 hc)
  have h2 := PowerField.words_reduce4 hv (h4 h1)
  have ht : k % (3 * keccakBits) / keccakBits < 3 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.mod_lt _ (by decide))
  unfold PowerField.split
  generalize k / (3 * keccakBits) = q
  match q with
  | 0 => exact hc _ ht
  | 1 => exact h1 _ ht
  | _ + 2 => exact h2 _ ht

/-! ## The state -/

section
variable [Kraken.Labels] [End] {G C : Label → Nat} {S B : Nat}

/-- The arguments for a library that owns the hole. -/
abbrev argsF (C : Label → Nat) (col : Array K) (cl : KeccakClaim) (σ : RtState) : LayerArgs := rowArgs (argsA C 1 col cl σ) InHole

omit [End] in
/-- The numbers of a proof of one step. -/
theorem args_nums (col : Array K) {cl : KeccakClaim} (hp : cl.point.length = 6) (σ : RtState) {x : LayerState} {n : Nat} :
    firstL (argsF C col cl σ) = ⟨2, 2, 2⟩ ∧ nRows (argsF C col cl σ) = 4 ∧ (firstPt (argsF C col cl σ)).length = 1 ∧ (roundsOf (argsF C col cl σ) n).length = 2 ∧
      ∀ z, (firstPads (argsF C col cl σ) n x #[]).getD z zeroRow = zeroRow := by
  obtain ⟨f, hf⟩ := witness_small (steps := 1) (Nat.le_refl 1) (by decide) col fun _ ↦ 0
  have hw : (argsF C col cl σ).witness = ⟨⟨9, 12⟩, [⟨0, 1, f⟩], 1, none⟩ := hf
  have hk : packLog (argsF C col cl σ).steps = 5 := packLog_small (steps := 1) (by decide)
  have hL : firstL (argsF C col cl σ) = ⟨2, 2, 2⟩ := by unfold firstL; rw [hk, hw]; rfl
  refine ⟨hL, by unfold nRows; rw [hk]; rfl, ?_, ?_, fun z ↦ ?_⟩
  · unfold firstPt
    rw [hL]
    show (cl.point.drop 5).length = 1
    rw [List.length_drop, hp]
  · unfold ProverX64V3Clmul.KeccakGkr.ProveLayer.roundsOf ProverAsm.Model.KeccakGkr.Layer.LayerWitness.rounds
    rw [hw, List.length_map, List.length_range]
    simp [layerView, ProverAsm.Model.KeccakGkr.Layer.Shape.segments]
  · unfold firstPads tablePadsW
    rw [hw, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
    split
    · rw [Option.getD_some]
      split
      · split
        · rename_i hh
          exact absurd (show 1 < 2 ^ 9 / 512 from hh) (by decide)
        · rfl
      · rfl
    · rfl

omit [End] in
/-- **The state at `5188`** for the call of `layer_entry_at`. -/
theorem first_cut_at (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 0x100000) (hS' : 108664 ≤ S) {σ : RtState} {d : DataMem} {n : Nat} {cl : KeccakClaim} {col : Array K}
    (h : ProverX64V3Clmul.KeccakGkr.ProveLayer.Row.LayerEntry ((wrt B).unmapped InHole) S tbP cellW (C scratchDtpoffLabel) (argsF C col cl σ) n (mA d n)) (g : Good C σ d (nexts 0x10000510 sizes))
    (hz : ∀ k < 9600, WordAt d (pA + BitVec.ofNat 64 (8 * k)) 8 0) (hp : cl.point.length = 6) :
    ∃ (x : LayerState) (padsW : Array WRow) (sp : Sponge) (pf : List UInt8) (σ' : RtState) (d' : DataMem),
      FirstCut ((wrt B).unmapped InHole) S (argsF C col cl σ) n (mA d n) (scW C).lines ptrsA x padsW sp pf ⟨65536, prA⟩ σ' cwA ebA slA (mF C d') := by
  obtain ⟨x, sp, pf, hdr, hpe⟩ := at_plays (argsF C col cl σ) n 4 spongeZ (List.replicate 24 0) (by decide)
  have hlen : x.rs.length = 4 := at_len hdr (by show 4 ≤ cl.point.length; omega)
  have hsent : pf.length ≤ 24 + 24 * (47 + 3 * 4) := (Round.at_sent hdr).trans (Nat.le_of_eq (by show (List.replicate 24 (0 : UInt8)).length + _ = _; rw [List.length_replicate]))
  have hb := ToSkip.point_basis hdr
  obtain ⟨st, hst⟩ := ProverAsm.Witness.stateBytes_exists sp hpe
  have hstl : st.length = 240 := ProverAsm.Transcript.X64Tier.stateBytes_length hst
  obtain ⟨hL, hN, hpt, hrl, hpads⟩ := args_nums (C := C) col hp σ (x := x) (n := n)
  have hmem : ∀ e ∈ wordsF (argsF C col cl σ) n (mA d n) x st pf, (e.1, e.2.1) ∈ placesF := fun e he ↦ by
    rw [← wordsF_places (argsF C col cl σ) n (mA d n) x st pf]
    exact List.mem_map_of_mem (f := fun e : Put ↦ (e.1, e.2.1)) he
  obtain ⟨σ', d', s⟩ := g.step hF hT sizesF (wordsF (argsF C col cl σ) n (mA d n) x st pf) (by decide) (by decide +kernel) (fun e he ↦ by rw [blocksF_at]; exact placesF_room _ (hmem e he))
    (by
      have h := placesF_apart
      rw [← wordsF_places (argsF C col cl σ) n (mA d n) x st pf, List.pairwise_map] at h
      exact h)
  have g' := s.good
  have W : Words d' (wordsF (argsF C col cl σ) n (mA d n) x st pf) := s.words
  have none0 : ∀ {e : DataMem} {σ1 : RtState} {t : Nat}, Good C σ1 e t → NoneOf InHole e := fun g q hq ↦ g.none' q (Nat.le_trans (by decide) hq.1)
  have he : LEntry ((argsF C col cl σ).call ((wrt B).unmapped InHole) S (mA d n)) := h.entry (S0 := 0) hS'
  -- The blocks.
  have live : ∀ b ∈ blocksF, b ∈ σ'.live := fun b hb ↦ (s.live b).2 (.inl (by rw [blocksF_at]; exact hb))
  have src : ∀ b ∈ blocksF, ∀ q, InRange b.1 b.2 q → σ.own q := fun b hb q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    exact s.from' b (by rw [blocksF_at]; exact hb) i hi
  have calm : ∀ b ∈ blocksF, Calm' C σ' d' b := fun b hb ↦ s.calm b (by rw [blocksF_at]; exact hb)
  have btop : ∀ b ∈ blocksF, b.1.toNat + b.2 ≤ 0x20000000 := by decide +kernel
  have isome : ∀ q : BitVec 64, (d.get? q).isSome → (d'.get? q).isSome := fun q hq ↦ g'.some' q (by
    by_contra hn
    rw [g.none' q (by omega)] at hq
    exact absurd hq (by simp))
  -- Where the memory is the entry's.
  have cls : ∀ q, ¬σ.own q → ¬(0x20FEDCE0 ≤ q.toNat ∧ q.toNat < 0x21000008) → ¬InRange sA 288 q → d'.get? q = d.get? q := fun q h1 h2 h3 ↦ s.same q h1 fun e he hq ↦ by
    have hq' := in_nat (r := (e.1, e.2.1)) hq (by
      have h0 : ∀ r ∈ placesF, r.1.toNat + r.2 ≤ 0x28000000 := by decide +kernel
      exact h0 _ (hmem e he))
    dsimp only at hq'
    rcases placesF_cls _ (hmem e he) with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨b, hb, a1, a2⟩
    · dsimp only at a1 a2
      exact h2 ⟨Nat.le_trans a1 hq'.1, by omega⟩
    · dsimp only at a1 a2
      exact h3 ((NativeRustcX64.Sym.inRange_iff (show sA.toNat + 288 ≤ 2 ^ 64 by decide)).mpr (by omega))
    · dsimp only at a1 a2
      have := btop b hb
      exact h1 (src b hb q ((NativeRustcX64.Sym.inRange_iff (by omega)).mpr (by omega)))
  have area : ∀ q : BitVec 64, 0x20000000 ≤ q.toNat → q.toNat < 0x28000000 → ¬σ.own q := fun q a1 a2 ho ↦ by
    have := own_at (g.own q ho)
    omega
  have scr : ∀ q : BitVec 64, 0x20FEDCE0 ≤ q.toNat → q.toNat < 0x21000008 → scratch (mA d n) S q := fun q a1 a2 ↦ by
    have e : (rspOf (mA d n) - BitVec.ofNat 64 S).toNat = 0x21000008 - S := by
      show (0x21000008#64 - BitVec.ofNat 64 S).toNat = _
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    show InRange _ S q
    exact (NativeRustcX64.Sym.inRange_iff (by rw [e]; omega)).mpr (by rw [e]; omega)
  have noShare : ∀ q, (XG C).Shared (scW C).lines d' q → ¬σ.own q ∧ d'.get? q = d.get? q := fun q hq ↦ by
    have h0 := (s.shared q).1 hq
    have h1 := (g.disp.own q h0).1
    exact ⟨h1, s.same' q h1 (where_area hF hT (g.shared q h0))⟩
  -- The frame.
  have lfE : ∀ o, lf (mA d n) o = lA + BitVec.ofNat 64 o := fun o ↦ congrArg (· + BitVec.ofNat 64 o) (show ((0x21000008#64 - 48#64) &&& BitVec.ofInt 64 (-32)) - 74464#64 = lA by decide)
  have F0 := words_at W (a := lA) (n := 6232) (f := fun k ↦ (frW (argsF C col cl σ) (mA d n) x k).toNat) (by simp [wordsF]) fun _ _ ↦ BitVec.isLt _
  have F : ∀ k < 6232, ∀ {o v : Nat}, o = 8 * k → (frW (argsF C col cl σ) (mA d n) x k).toNat = v → WordAt d' (lf (mA d n) o) 8 v := fun k hk o v ho hv ↦ by
    subst ho hv
    rw [lfE]
    exact F0 k hk
  have F2 : ∀ k < 6232, ∀ {o j v : Nat}, o + j = 8 * k → (frW (argsF C col cl σ) (mA d n) x k).toNat = v → WordAt d' (lf (mA d n) o + BitVec.ofNat 64 j) 8 v := fun k hk o j v ho hv ↦ by
    rw [lfE, BitVec.add_assoc, ← BitVec.ofNat_add, ← lfE]
    exact F k hk ho hv
  have hv : (fieldW x.s).Valid x.s := valid_fieldOf (basisAt_spec hb)
  have EL : ∀ {a : BitVec 64} {n' : Nat} {f : Nat → E}, wput a (3 * n') (limbs ((List.range n').map f)) ∈ wordsF (argsF C col cl σ) n (mA d n) x st pf → ElemsAt d' a n' f := elems_put W
  have field : FieldOk (argsF C col cl σ) (mA d n) ptrsA.toPtrs2 x.s (mF C d') := by
    have m3 : ∀ j < 3, (BitVec.ofNat 64 ((fieldW x.s).modulus j)).toNat = (fieldW x.s).modulus j := fun j hj ↦ by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (hv.modulus_words j hj)
    refine ⟨⟨Round.usize_word (F2 195 (by decide) rfl rfl), Round.usize_word (F2 196 (by decide) rfl rfl), ⟨by rw [lfE]; unfold NoWrap; decide, fun j hj ↦ ?_⟩, F2 205 (by decide) rfl ?_, ⟨by unfold NoWrap; decide, ?_⟩,
      fun k hk ↦ hv.modulus_words k hk, hv.barrett_words 2 (by decide)⟩, F 199 (by decide) rfl rfl, EL (by simp [wordsF]), fun j hj k hk ↦ ?_⟩
    · rw [BitVec.add_assoc, show (48#64 : BitVec 64) + BitVec.ofNat 64 (8 * j) = BitVec.ofNat 64 (48 + 8 * j) from (BitVec.ofNat_add 48 (8 * j)).symm]
      match j, hj with
      | 0, _ => exact F2 200 (by decide) rfl (m3 0 (by decide))
      | 1, _ => exact F2 201 (by decide) rfl (m3 1 (by decide))
      | 2, _ => exact F2 202 (by decide) rfl (m3 2 (by decide))
    · show (BitVec.ofNat 64 ((fieldW x.s).barrett 2)).toNat = _
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (hv.barrett_words 2 (by decide))
    · exact words_at W (f := fun n ↦ (basisAt x.s (n / 768) (n % 768 / 3) (n % 3)).toNat) (by simp [wordsF]) fun _ _ ↦ BitVec.isLt _
    · have := words_at W (a := ptrsA.polys) (n := 4800) (f := fun n ↦ ((weightPolys (basisAt x.s) cl).getD (n / 3) (fun _ ↦ 0) (n % 3)).toNat) (by simp [wordsF, argsF, rowArgs, argsA]) (fun _ _ ↦ BitVec.isLt _) (3 * j + k) (by omega)
      rw [show (3 * j + k) / 3 = j by omega, show (3 * j + k) % 3 = k by omega, show 8 * (3 * j + k) = 24 * j + 8 * k by omega, BitVec.ofNat_add, ← BitVec.add_assoc] at this
      exact this
  have roundOk : RoundOk (argsF C col cl σ) (mA d n) ptrsA x.s (mF C d') :=
    ⟨⟨F 144 (by decide) rfl rfl, F 147 (by decide) rfl rfl, F 150 (by decide) rfl rfl⟩, F 151 (by decide) rfl rfl, EL (by simp [wordsF]),
      ⟨by unfold NoWrap; decide, words_at W (by simp [wordsF, fieldW]) (split_words hb _)⟩, ⟨by unfold NoWrap; decide, words_at W (by simp [wordsF]) (words_rowWords _ _)⟩⟩
  have rows : RowsAt d' pA (firstPads (argsF C col cl σ) n x #[]) 2 := fun z hz2 ↦ ⟨by
      show (pA + BitVec.ofNat 64 (38400 * z)).toNat + _ ≤ _
      have hpA : pA.toNat = 0x10038930 := rfl
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, hpA, Nat.mod_eq_of_lt (show 38400 * z < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
      omega, fun w hw ↦ by
    rw [hpads z, BitVec.add_assoc, ← BitVec.ofNat_add, show 38400 * z + 8 * w = 8 * (4800 * z + w) by omega]
    refine (hz (4800 * z + w) (by omega)).of_agree fun i hi ↦ ?_
    have hr : InRange pA 76800 (pA + BitVec.ofNat 64 (8 * (4800 * z + w)) + BitVec.ofNat 64 i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ProverAsm.Runtime.inRange_add (by omega)
    have hq := in_nat (r := (pA, 76800)) hr (by decide)
    rw [show (pA, 76800).1.toNat = 0x10038930 from rfl] at hq
    refine cls _ (fun ho ↦ ?_) (by omega) fun h3 ↦ by
      have := in_nat (r := (sA, 288)) h3 (by decide)
      rw [show (sA, 288).1.toNat = 0x21002000 from rfl] at this
      omega
    exact (he.rsOff _ ⟨(pA, 76800), by simp [LCall.rs, ProverX64V3Clmul.KeccakGkr.Prove.scratchBlocks, argsF, rowArgs, argsA, LayerArgs.call], hr⟩).2.2.2.2.1 (.inl ho)⟩
  have FL : FirstL (argsF C col cl σ) (mA d n) ptrsA x (firstPads (argsF C col cl σ) n x #[]) cwA ebA (mF C d') := {
    words0 := ⟨F 246 (by decide) rfl rfl, F 74 (by decide) rfl rfl, F 75 (by decide) rfl rfl, F 134 (by decide) rfl rfl, F 40 (by decide) rfl rfl, F 136 (by decide) rfl rfl, F 137 (by decide) rfl rfl⟩
    words1 := ⟨F 3 (by decide) rfl rfl, F 19 (by decide) rfl hp.symm, F 70 (by decide) rfl rfl⟩
    words3 := ⟨F 1 (by decide) rfl rfl, F 39 (by decide) rfl rfl, F 43 (by decide) rfl rfl, ⟨F 194 (by decide) rfl rfl, F 195 (by decide) rfl rfl⟩, ⟨F 197 (by decide) rfl rfl, F 198 (by decide) rfl rfl⟩,
      ⟨F 177 (by decide) rfl rfl, F2 178 (by decide) rfl rfl, F 124 (by decide) rfl rfl⟩, F 179 (by decide) rfl hp.symm, F 180 (by decide) rfl rfl, F 181 (by decide) rfl hlen.symm,
      by rw [hlen]; exact EL (by simp [wordsF])⟩
    words4 := ⟨F 104 (by decide) rfl rfl, ⟨F 142 (by decide) rfl rfl, F 143 (by decide) rfl rfl⟩, ⟨F 145 (by decide) rfl rfl, F 146 (by decide) rfl rfl⟩, F 148 (by decide) rfl rfl, F 149 (by decide) rfl rfl⟩
    field := field
    roundOk := roundOk
    kappa := ⟨⟨F 206 (by decide) rfl rfl, F2 207 (by decide) rfl rfl, F 230 (by decide) rfl rfl, F2 231 (by decide) rfl rfl, F 208 (by decide) rfl rfl, F2 209 (by decide) rfl rfl⟩, F 125 (by decide) rfl rfl⟩
    value := ⟨Round.word_kw (F 236 (by decide) rfl rfl), Round.word_kw (F2 237 (by decide) rfl rfl), Round.word_kw (F2 238 (by decide) rfl rfl)⟩
    lenX := ⟨hlen, by show 4 ≤ cl.point.length; omega⟩
    sizes := ⟨by rw [hN]; rfl, rfl⟩
    layout := by rw [hL]; exact ⟨F 223 (by decide) rfl rfl, F 224 (by decide) rfl rfl, F 225 (by decide) rfl rfl⟩
    layout' := by rw [hL]; exact ⟨F 100 (by decide) rfl rfl, F 36 (by decide) rfl rfl, F 57 (by decide) rfl rfl⟩
    powers := F 54 (by decide) rfl rfl
    scratch := F 228 (by decide) rfl rfl
    nRest := F 132 (by decide) rfl (by show 1 = cl.point.length - 5; omega)
    halves := ⟨⟨F 130 (by decide) rfl rfl, F 102 (by decide) rfl (by show 19200 = 4800 * nRows _; rw [hN])⟩, F 106 (by decide) rfl rfl, F 82 (by decide) rfl (by show 9600 = 2400 * nRows _; rw [hN])⟩
    pads := ⟨F 58 (by decide) rfl rfl, F 52 (by decide) rfl rfl⟩
    padRows := rows
    group := by rw [hL]; exact F 140 (by decide) rfl rfl
    eq := by rw [hpt]; exact ⟨F 156 (by decide) rfl rfl, F 157 (by decide) rfl rfl, F 158 (by decide) rfl rfl⟩
    eqs := by rw [hpt]; exact EL (by simp [wordsF])
    counts := ⟨F 12 (by decide) rfl (by show 1 = firstTasks _; unfold firstTasks; rw [hL]; decide), F 20 (by decide) rfl (by show 1 = firstGroups _; unfold firstGroups; rw [hL]; decide)⟩ }
  -- The run so far.
  have ownU : ∀ q, (σ'.addOwn InHole).own q → (σ.addOwn InHole).own q := fun q hq ↦ hq.imp_left (s.own q)
  have prov : ∀ q, σ.own q → Prov ((argsF C col cl σ).call ((wrt B).unmapped InHole) S (mA d n)) q := fun q hq ↦ .inl (.inl hq)
  have hbl : ((slA, 640 * (argsF C col cl σ).X.T) :: firstBl (argsF C col cl σ) ptrsA cwA ebA) = (slA, 1280) :: blocksF.take 13 := by
    unfold firstBl
    rw [hpt, show (argsF C col cl σ).claim.point.length = 6 from hp]
    rfl
  have sub : ∀ b ∈ (slA, 1280) :: blocksF.take 13, b ∈ blocksF ∧ 0 < b.2 ∧ b.1.toNat + b.2 ≤ prA.toNat := by decide +kernel
  have hpr : (prA, 65536) ∈ blocksF := by decide +kernel
  have psB : ∀ r ∈ (ProverX64V3Clmul.KeccakGkr.ProveLayer.hT ((argsF C col cl σ).call ((wrt B).unmapped InHole) S (mA d n)) ⟨65536, prA⟩).blocks, r = (prA, 65536) := fun r hr ↦ by
    have e : (ProverX64V3Clmul.KeccakGkr.ProveLayer.hT ((argsF C col cl σ).call ((wrt B).unmapped InHole) S (mA d n)) ⟨65536, prA⟩).blocks = [(prA, 65536)] := by
      show PsHeap.blocks ⟨⟨65536, prA⟩, ⟨0, 8⟩, []⟩ = _
      decide
    rw [e] at hr
    exact List.mem_singleton.1 hr
  have T : ∀ k < 6, ∀ {v : Nat}, ([65536, prA.toNat, pf.length, 0, 8, 0] : List Nat)[k]? = some v → v < 2 ^ 64 → WordAt d' (sA + 240#64 + BitVec.ofNat 64 (8 * k)) 8 v := fun k hk v hv h64 ↦
    lput_word W (l := [65536, prA.toNat, pf.length, 0, 8, 0]) (by simp [wordsF]) k hk hv h64
  have tr : ProverStateAt (σ'.addOwn InHole) d' sA sp pf [] ⟨⟨65536, prA⟩, ⟨0, 8⟩, []⟩ := by
    refine ⟨⟨st, hst, fun i hi ↦ ?_⟩, ⟨⟨T 0 (by decide) rfl (by decide), T 1 (by decide) rfl (by decide), T 2 (by decide) rfl (by omega), by show pf.length ≤ 65536; omega⟩, fun b hb ↦ ?_, fun i hi ↦ ?_⟩,
      ⟨T 3 (by decide) rfl (by decide), T 4 (by decide) rfl (by decide), T 5 (by decide) rfl (by decide), Nat.le_refl 0⟩, fun b hb ↦ absurd hb List.not_mem_nil, rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero i),
      by unfold ProverAsm.Statement.TranscriptTier.Disjoint NoWrap Apart; decide⟩
    · have h := W (sA, 240, fun i ↦ st.getD i 0) (by simp [wordsF]) i (show i < 240 by omega)
      refine h.trans (congrArg some ?_)
      show st.getD i 0 = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    · obtain rfl : b = (prA, 65536) := by simpa [VecHdr.block] using hb
      exact ⟨live _ hpr, fun i hi ↦ g'.some' _ (by have := in_nat (r := (prA, 65536)) (ProverAsm.Runtime.inRange_add hi) (by decide); have := btop _ hpr; dsimp only at *; omega), by unfold NoWrap; decide⟩
    · have h := W (prA, 65536, fun i ↦ pf.getD i 0) (by simp [wordsF]) i (show i < 65536 by omega)
      refine h.trans (congrArg some ?_)
      show pf.getD i 0 = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have D := g'.disp
  have off' : ∀ {q : BitVec 64}, (d'.get? q).isSome → ¬σ'.own q → ¬(σ'.addOwn InHole).own q := fun hm ho h' ↦ h'.elim ho fun hq ↦ by rw [none0 g' _ hq] at hm; exact absurd hm (by simp)
  have run : LRun ((argsF C col cl σ).call ((wrt B).unmapped InHole) S (mA d n)) (scW C).lines ((slA, 1280) :: blocksF.take 13) sp pf ⟨65536, prA⟩ (σ'.addOwn InHole) (mF C d') := {
    frame := ⟨fun q _ hq ↦ isome q hq, ⟨σ', rfl, ⟨_, g'.inv⟩, none0 g'⟩, g'.apart.addOwn (none0 g'), fun q hq ↦ cls q (fun ho ↦ hq (.inl (.inl ho))) (fun hr ↦ hq (.inr (.inl (.inl (scr q hr.1 hr.2))))) fun hr ↦ hq (.inr (.inl (.inr (.inr (.inr (.inl hr)))))),
      fun q hq ↦ .inl (ownU q hq), g'.got.addOwn (none0 g'), s.threads⟩
    ret := ProverAsm.Commit.X64.Keep.retOf_congr rfl fun i hi ↦ by
      have e : (rspOf (mA d n) + BitVec.ofNat 64 i).toNat = 0x21000008 + i := ProverAsm.Witness.EntryLoaded.nat_add (A := 0x21000008) (by show 0x21000008 + i < _; omega)
      refine cls (rspOf (mA d n) + BitVec.ofNat 64 i) (area _ ?_ ?_) ?_ fun h3 ↦ ?_
      · rw [e]; omega
      · rw [e]; omega
      · rw [e]; omega
      · have h3 := in_nat (r := (sA, 288)) h3 (by decide)
        rw [e, show (sA, 288).1.toNat = 0x21002000 from rfl] at h3
        omega
    hole := fun q hq _ ↦ by rw [show (mF C d').dmem.get? q = none from none0 g' q hq]; rfl
    keep := fun b hb _ _ _ ↦ (s.live b).2 (.inr hb)
    newLive := fun b hb hn q hq ↦ prov q (by
      rcases (s.live b).1 hb with h | h
      · rw [blocksF_at] at h
        exact src b h q hq
      · exact absurd h hn)
    blocks := fun b hb ↦ ⟨live b (sub b hb).1, (sub b hb).2.1, fun q hq ↦ prov q (src _ (sub b hb).1 q hq)⟩
    blApart := by unfold Apart; decide +kernel
    blOff := fun b hb q hq ↦ by
      obtain ⟨h1, h2, h3⟩ := sub b hb
      have ht := btop b h1
      have hq' := in_nat hq (by omega)
      refine ⟨((calm b h1).2 q hq).2.1, fun h ↦ ?_, fun ⟨r, hr, h⟩ ↦ ?_⟩
      · have h := in_nat (r := (sA, 288)) h (by decide)
        rw [show (sA, 288).1.toNat = 0x21002000 from rfl] at h
        omega
      · rw [psB r hr] at h
        have h := in_nat (r := (prA, 65536)) h (by decide)
        dsimp only at h
        omega
    disp := D.of_agree (fun _ _ ↦ rfl) (fun q hq ↦ off' (D.mapped q hq) (D.own q hq).1) (fun i hi ↦ (D.tls i hi).2.1) ⟨rfl, rfl⟩ (fun i hi q hq ↦ have hx := (D.tls i hi).2.2.2.2.2.1 q hq; ⟨hx.1, off' hx.1 hx.2.1⟩) fun _ hb ↦ .inl hb
    linesFrom := fun i hi q hq ↦ .inr (.inr (.inl ⟨i, hi, hq⟩))
    stackX := fun q hq hs ↦ by
      have hs0 := (s.shared q).1 hs
      rcases hq with h | h | ⟨r, hr, h⟩ | h
      · exact he.shared q (.inl h) hs0
      · exact he.shared q (.inr (.inr (.inl h))) hs0
      · rw [psB r hr] at h
        exact ((calm _ hpr).2 q h).2.1 hs
      · exact he.shared q (.inr (.inr (.inr (.inl h)))) hs0
    ps := tr
    pvFrom := fun q ⟨r, hr, h⟩ ↦ prov q (src _ hpr q (by
      obtain rfl : r = (prA, 65536) := by simpa [VecHdr.block] using hr
      exact h))
    since := fun hT2 ↦ .of_agree (fun q _ hq ↦ isome q hq) (fun q hq ↦ .inl (.inl (ownU q hq))) (fun w hw q h ↦ .inl (.inr (.inr ⟨w, hw, h⟩))) s.threads (ProverX64V3Clmul.Runtime.PoolAt.array (g.disp.pool hT2).pool).2
      (fun q hq ↦ (noShare q (ProverX64V3Clmul.Mle.FillTab.Disp.shared_of_workers hT2 hq)).2) fun q hq ↦ (noShare q (g.disp.shared_of_id hq)).2 }
  have SV := words_at W (a := 0x20FFFFD8#64) (n := 6) (f := fun k ↦ (reg (mA d n) ([.rbx, .r12, .r13, .r14, .r15, .rbp].getD k .rbx)).toNat) (by simp [wordsF]) fun _ _ ↦ BitVec.isLt _
  have SV' : ∀ k < 6, ∀ {p : BitVec 64} {v : Nat}, p = 0x20FFFFD8#64 + BitVec.ofNat 64 (8 * k) → (reg (mA d n) ([.rbx, .r12, .r13, .r14, .r15, .rbp].getD k .rbx)).toNat = v → WordAt d' p 8 v := fun k hk p v h1 h2 ↦ by
    subst h1 h2
    exact SV k hk
  have e0 : rspOf (mA d n) = 0x21000008#64 := rfl
  have saved : ProverAsm.Contract.Prove.Cut.Saved (rbpSlots (mA d n)) (mA d n) d' := fun r hr ↦ by
    simp only [rbpSlots, e0, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact SV' 0 (by decide) (by decide) rfl
    · exact SV' 1 (by decide) (by decide) rfl
    · exact SV' 2 (by decide) (by decide) rfl
    · exact SV' 3 (by decide) (by decide) rfl
    · exact SV' 4 (by decide) (by decide) rfl
    · exact SV' 5 (by decide) (by decide) rfl
  have SL := words_at W (a := slA) (n := 160) (f := fun k ↦ if k % 80 = 0 then 18446744073709551615 else 0) (by simp [wordsF]) fun k _ ↦ by split <;> decide
  refine ⟨x, _, sp, pf, σ'.addOwn InHole, d', {
    pt := ⟨?_, show 0x21000000#64 = rspOf (mA d n) - 8#64 by rw [e0]; rfl, rfl, saved, hbl ▸ run⟩
    keep := FL
    empty := fun w hw ↦ ?_
    view := ⟨F 1432 (by decide) rfl rfl, F 1433 (by decide) rfl rfl, F 1434 (by decide) rfl rfl⟩
    job := ⟨F 126 (by decide) rfl rfl, F 127 (by decide) rfl rfl⟩
    outer := ⟨F 376 (by decide) rfl rfl, F 378 (by decide) rfl rfl, F 214 (by decide) rfl rfl, F 215 (by decide) rfl rfl⟩
    caps := ⟨F 164 (by decide) rfl rfl, F 165 (by decide) rfl rfl, F 166 (by decide) rfl rfl, F 167 (by decide) rfl rfl, F 168 (by decide) rfl rfl, F 169 (by decide) rfl rfl, F 170 (by decide) rfl rfl, F 171 (by decide) rfl rfl,
      F 172 (by decide) rfl rfl, F 173 (by decide) rfl rfl⟩
    tasks := ⟨F 85 (by decide) rfl (by show 1 = firstTasks _; unfold firstTasks; rw [hL]; decide), F 217 (by decide) rfl (by show 1 = firstGroups _; unfold firstGroups; rw [hL]; decide)⟩
    dstP := F 188 (by decide) rfl rfl
    write := ⟨F 191 (by decide) rfl rfl, F 192 (by decide) rfl rfl⟩
    maps := ⟨F 232 (by decide) rfl rfl, fun i hi ↦ ?_⟩
    rowMaps := ⟨F 129 (by decide) rfl rfl, fun t ht o ho i hi ↦ ?_⟩
    layer := ⟨F 138 (by decide) rfl rfl, F 139 (by decide) rfl rfl, hrl, words_at W (by simp [wordsF]) fun _ _ ↦ BitVec.isLt _⟩
    regs := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    padsOf := ⟨#[], fun i k _ ↦ by rw [Array.getD_eq_getD_getElem?, Array.getElem?_empty]; exact Nat.two_pow_pos 64, rfl⟩
    drive := hdr }⟩
  · show lA = lf (mA d n) 0 - 16#64 + BitVec.ofNat 64 16
    rw [lfE]
    decide
  · have hw : w < 2 := hw
    have h := SL (80 * w) (by omega)
    rw [ite_eq_left (Nat.mul_mod_right 80 w), show 8 * (80 * w) = 640 * w by omega] at h
    exact h
  · have hi : i < 1 := hi
    obtain rfl : i = 0 := by omega
    have h := W _ (show wput lA 6232 (fun k ↦ (frW (argsF C col cl σ) (mA d n) x k).toNat) ∈ _ by simp [wordsF]) 1464 (show 1464 < 8 * 6232 by decide)
    rw [lfE, BitVec.add_zero]
    have e : (frW (argsF C col cl σ) (mA d n) x 183).toNat = 1 := rfl
    refine h.trans (congrArg some ?_)
    show UInt8.ofNat ((frW (argsF C col cl σ) (mA d n) x 183).toNat / 256 ^ 0) = 1
    rw [e]
    rfl
  · have h := W (lA + 49856#64, 24576, fun i ↦ UInt8.ofNat (nibbleTable (firstMats x (i / 768) (i % 768 / 32)) (i % 32))) (by simp [wordsF]) (768 * t + 32 * o + i) (show _ < 24576 by omega)
    dsimp only at h
    rw [show (768 * t + 32 * o + i) / 768 = t by omega, show (768 * t + 32 * o + i) % 768 / 32 = o by omega, show (768 * t + 32 * o + i) % 32 = i by omega] at h
    refine wordAt_of_digits (ProverX64V3Clmul.KeccakGkr.Layer.TablePass.nibbleTable_lt _ _) fun j hj ↦ ?_
    obtain rfl : j = 0 := by omega
    rw [lfE, BitVec.add_zero, Nat.pow_zero, Nat.div_one]
    exact h

end

/-! ## On the host -/

open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Witness.PlaceCells (startOf)
open ProverAsm.Witness.Place.All (cellsAt)
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Round (RoundLinked RoundCtx)
open ProverAsm.Witness.ColdLib

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **All premises of `first_to_last` hold together**, with two threads, for each layer: those of `layer_round_two`, and a state at the first table's dispatch. -/
theorem first_rows_two : ∃ (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (off k S : Nat), ProverX64V3Clmul.KeccakGkr.ProveLayer.Row.BusCalls rt S0 Sw tb cell off ∧ HoleOff rt ∧
    Placed ProverX64V3Clmul.KeccakGkr.ProveLayer.Row.layerCode k ∧ ProverX64V3Clmul.KeccakGkr.ProveLayer.Row.layerStack S0 ≤ S ∧ rt.budget = S0 ∧ RoundLinked ∧
    ∀ n < keccakDepth, ∃ (a : LayerArgs) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs3) (x : LayerState) (padsW : Array WRow) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (σ : RtState)
      (cw eb sl : BitVec 64) (st : MachineState), a.X.T = 2 ∧ 640 * a.X.T < 2 ^ 63 ∧ ProverX64V3Clmul.KeccakGkr.ProveLayer.Row.LayerEntry rt S tb cell off a n m0 ∧ LinkedAt rt S tb a m0 ∧
        FirstCut rt S a n m0 lines P x padsW sp pf pv σ cw eb sl st.data ∧ st.pc = Host.addrOf (k + 5188) := by
  obtain ⟨_⟩ := end_exists
  have hB := States.busCalls_two (startOf cellsAt scratchDtpoffLabel)
  obtain ⟨k, hk⟩ := ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.placed_in hB.list 6 34 rfl rfl
  obtain ⟨col, -, hcol⟩ := column_exists 5 #[(default : KeccakState)]
  obtain ⟨cl, hp, hw, hmu⟩ := claim_exists
  refine ⟨_, _, _, _, _, _, k, ProverX64V3Clmul.KeccakGkr.ProveLayer.Row.layerStack States.holeLib.budget, ⟨hB.list, hB.more, hB.contracts, hB.df, Nat.le_trans (by omega) hB.worker⟩, States.holeOff_lib, hk, Nat.le_refl _, rfl,
    round_linked hostFacts2, fun n hn ↦ ?_⟩
  obtain ⟨σ, d, h, g, hz, hq⟩ := layer_entry_at (B := States.libBudget) (S := ProverX64V3Clmul.KeccakGkr.ProveLayer.Row.layerStack States.holeLib.budget) hostFacts2 ColdFill.threads2 (by decide) (inputs := #[default])
    (Nat.le_refl 1) (by decide) hcol hn hp hw hmu
  have h' := row_addOwn (U := InHole) h fun q hq ↦ g.none' q (Nat.le_trans (by decide) hq.1)
  obtain ⟨x, padsW, sp, pf, σ', d', H⟩ := first_cut_at hostFacts2 ColdFill.threads2 (by decide) (by decide) h' g hz hp
  have hl := linked_at (S := ProverX64V3Clmul.KeccakGkr.ProveLayer.Row.layerStack States.holeLib.budget) (B := States.libBudget) hostFacts2 ColdFill.threads2 (a := argsA _ 1 col cl σ) (m := mA d n) rfl rfl g hq
  rw [show cellW = tbP + addrOf workerIdDtpoffLabel from by rw [tb_eq]; rfl] at h'
  exact ⟨_, _, _, _, x, padsW, sp, pf, _, _, _, _, _, { data := _, pc := _ }, rfl, by show 640 * 2 < 2 ^ 63; decide, h', hl, H, rfl⟩

#guard_axioms first_cut_at
#guard_axioms first_rows_two

end ProverAsm.Witness.LayerTwo
