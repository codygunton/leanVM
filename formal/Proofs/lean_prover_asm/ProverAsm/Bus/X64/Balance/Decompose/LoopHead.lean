module

public import ProverAsm.Bus.X64.Balance.Decompose.LoopWords
public import ProverAsm.Bus.X64.Balance.Decompose.Blocks0
import ProverAsm.Bus.X64.Balance.Length
import ProverAsm.Bus.X64.Balance.Share.Slots
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The head of the sides' loop is a cut of the loop's walks

`AtSide.loopStart`: at the head (4805) with no side done, over the present memory as the entry (`Over`), the walks' facts `PDec 0` hold; the origin's ghosts are the words of the frame, and they name the function's buffers (`Named`).
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64 ProverAsm.Model.Bus.Balance ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open ProverAsm.Contract.Bus (transcriptRun_bind)
open ProverAsm.Contract.Whir (CallKept)
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Bus.X64.Balance.Forms (InBlk Blocks)
open ProverAsm.Bus.X64.Balance.Decompose hiding sideW Held
open ProverAsm.Transcript.X64Tier.ObserveSite (limbX)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

@[expose] public section

/-- **The ghosts `G` of the loop's head name the function's buffers.** -/
structure Named (c : Call) (F : Fix) (z : BitVec 64 × Nat) (G : Nat → BitVec 64) : Prop where
  cw : G 33 = F.cw
  w : G 37 = F.w
  pub : G 38 = F.pub
  offs : ∀ l < 3, G (43 + 4 * l) = F.offs l
  point : G 55 = z.1 ∧ (G 54).toNat = z.2

/-- **At a cut of the loop**, over some cut of the function as its entry: the walks' cut `C` with the facts `P`, which name the entry's runtime, memory and arguments. -/
def Over [Host] (k : Nat) (c : Call) (C : Cut2) (P : RtState → MachineData → BalanceArgs → (Nat → BitVec 64) → MachineData → Prop) (st : MachineState) : Prop :=
  ∃ m1 σ1 lines R pv sp bytes, Body c σ1 lines (psBlocks c pv ++ R) 0 m1 ∧ Sent c pv sp bytes σ1 m1 ∧
    ∃ g, At2 k (here c.m0 m1) fsz (Quiet (countRt R σ1) c.S (sentArgs c.a pv sp bytes) (here c.m0 m1)) (Hp (countRt R σ1) (here c.m0 m1)) C (P (countRt R σ1) (here c.m0 m1) (sentArgs c.a pv sp bytes)) g st
      (rtRel (widen (sentArgs c.a pv sp bytes) (countRt R σ1)).own)

end

public section

section
variable [Kraken.Labels] {c : Call} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own own' : List (BitVec 64 × Nat)} {δ : Nat} {m : MachineData}

/-- The order of the held blocks does not matter. -/
theorem Body.permTo (h : Body c σ' lines own δ m) (hp : own.Perm own') : Body c σ' lines own' δ m :=
  ⟨{ h.call with
      old := fun b hb ↦ h.call.old b (hp.mem_iff.mpr hb)
      offLines := fun b hb ↦ h.call.offLines b (hp.mem_iff.mpr hb)
      own := ⟨fun b hb ↦ h.call.own.live b (hp.mem_iff.mpr hb), (hp.pairwise_iff fun h ↦ Or.symm h).mp h.call.own.apart, fun b hb ↦ h.call.own.stack b (hp.mem_iff.mpr hb)⟩ }, h.hole⟩

end

/-- Each side has a block. -/
theorem AtEntry.side_pos [Kraken.Labels] {c : Call} (hE : AtEntry c) {l : Nat} (hl : l < 3) : 0 < (sideBlks c.a l).length := by
  interval_cases l
  · simp [sideBlks, push, sidesOf, frameworkPush]
  · simp [sideBlks, pull, sidesOf, frameworkPull]
  · simpa [sideBlks, count, sidesOf] using honest_count hE.call.honest

theorem vb_of_pos {n : Nat} {b : BitVec 64 × Nat} (h : 0 < b.2) : vb n b = [(b.1, n * b.2)] := by
  unfold vb
  rw [ite_eq_right (by omega)]

section
variable [Kraken.Labels] {c : Call} {F : Fix} {z : BitVec 64 × Nat} {Fs : Nat → FormBufs} {Cs : ClaimBufs} {pv : VecHdr} {s : BusState} {sp : Sponge} {bytes : List UInt8} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}

omit [Kraken.Labels] in
/-- The prefix of the prover before the sides' loop, as the walks' facts have it. -/
theorem prefix_eq (a : BalanceArgs) : prefixScript a = (busAt a.L a.colsA 1).bind fun s ↦ .ret (s.w, s.beta, s.point) := by
  unfold prefixScript busAt busAt busStep productsA
  simp only [script_bind_assoc, script_ret_bind]
  have e : (layout (push a)).mu = busDepth a.L := push_mu a
  rw [e]
  rfl

omit [Kraken.Labels] in
theorem prefix_run {a : BalanceArgs} {sp0 : Sponge} (h : transcriptRun (busAt a.L a.colsA 1) sp0 = some (s, sp, bytes)) : transcriptRun (prefixScript a) sp0 = some ((s.w, s.beta, s.point), sp, bytes) := by
  rw [prefix_eq, transcriptRun_bind, h]
  simp [transcriptRun]

/-- The ghosts of the loop's head, read off the memory. -/
abbrev headG (c : Call) (d : MachineData) : Nat → BitVec 64 := cutG (headWs 0) (here c.m0 d)

omit [Kraken.Labels] in
/-- A `usize` is one number. -/
theorem usize_eq {d : DataMem} {a : BitVec 64} {x y : Nat} (h : UsizeAt d a x) (h' : UsizeAt d a y) : x = y := by
  have e := ProverAsm.Bus.X64.word_of_usizeAt h
  rw [ProverAsm.Bus.X64.word_of_usizeAt h'] at e
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h'.1, Nat.mod_eq_of_lt h.1] at this
  exact this.symm

omit [Kraken.Labels] in
theorem vec_cap {d : DataMem} {a : BitVec 64} {b : BitVec 64 × Nat} {len : Nat} (h : VecOf d a b len) : b.2 < 2 ^ 63 ∧ len ≤ b.2 ∧ UsizeAt d (off a 8) b.1.toNat ∧ UsizeAt d (off a 16) len := by
  obtain ⟨⟨cap, h0, h8, h16, h1, h2, -⟩, h3⟩ := h
  have e : cap = b.2 := by
    have e1 := ProverAsm.Bus.X64.word_of_usizeAt h0
    rw [ProverAsm.Bus.X64.word_of_usizeAt h3] at e1
    have := congrArg BitVec.toNat e1
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h3.1, Nat.mod_eq_of_lt h0.1, eq_comm] at this
  exact ⟨by omega, by omega, h8, h16⟩

/-- **The ghosts name the buffers**, and the numbers beside them. -/
theorem AtSide.named (h : AtSide c 0 F z Fs Cs pv s [] [] sp bytes σ' lines d) : Named c F z (headG c d) ∧ (headG c d 56).toNat = s.point.length ∧ (headG c d 40).toNat = 16 ∧
    (∀ l < 3, headG c d (57 + 7 * l) = sidePtr c l ∧ (headG c d (58 + 7 * l)).toNat = (sideBlks c.a l).length ∧ headG c d (59 + 7 * l) = F.sideW l ∧ (headG c d (60 + 7 * l)).toNat = 16 ∧
      (sideBeta s.beta l).toBytes = wordsBytes [headG c d (61 + 7 * l), headG c d (62 + 7 * l), headG c d (63 + 7 * l)] ∧ (headG c d (44 + 4 * l)).toNat = (sideBlks c.a l).length ∧ (headG c d (45 + 4 * l)).toNat = (sideLay c.a l).mu ∧
      headG c d (78 + l) = (Fs l).buf) ∧ headG c d 34 = BitVec.ofNat 64 Cs.buf.2 ∧ Cs.buf.2 < 2 ^ 63 ∧ headG c d 35 = Cs.buf.1 ∧ headG c d 36 = 0 := by
  have hW := headWs_framed 0 (by decide)
  have S := h.side
  have fu : ∀ {o : Nat} {v : Nat}, UsizeAt d.dmem (bf c.m0 o) v → FW c d o v := fun h ↦ ProverAsm.Bus.X64.wordAt_of_usizeAt h
  obtain ⟨z1, z2, z3, z4⟩ := vec_cap S.point.1
  obtain ⟨c1, -, c3, c4⟩ := vec_cap S.claims.1
  rw [bf_off] at z3 z4 c3 c4
  refine ⟨⟨cutG_ptr hW (o := 240) (by decide) S.sides.cwPtr, cutG_ptr hW (o := 592) (by decide) S.sides.wPtr, cutG_ptr hW (o := 600) (by decide) S.words0.pub, fun l hl ↦ ?_, cutG_ptr hW (o := 1400) (by decide) (fu z3),
    cutG_word hW (o := 1392) (by decide) (fu S.point.1.2) (by omega)⟩, cutG_word hW (o := 1408) (by decide) (fu z4) (by omega), cutG_word hW (o := 1096) (by decide) S.nPub (by decide), fun l hl ↦ ?_, ?_, c1, cutG_ptr hW (o := 256) (by decide) (fu c3), ?_⟩
  · obtain ⟨-, -, o3, -⟩ := vec_cap (S.words0.offs l hl).1
    rw [bf_off] at o3
    interval_cases l
    · exact cutG_ptr hW (o := 1304) (by decide) (fu o3)
    · exact cutG_ptr hW (o := 1336) (by decide) (fu o3)
    · exact cutG_ptr hW (o := 1368) (by decide) (fu o3)
  · obtain ⟨-, -, -, o4⟩ := vec_cap (S.words0.offs l hl).1
    obtain ⟨-, -, f3, -⟩ := vec_cap (S.forms l hl).1
    rw [bf_off] at o4 f3
    obtain ⟨b1, b2⟩ := S.sides.blocks l hl
    obtain ⟨-, b4⟩ := S.sides.layout l hl
    obtain ⟨b5, b6, -⟩ := S.sides.weights l hl
    have b7 := S.sides.betas l hl
    have lt1 : (sideBlks c.a l).length < 2 ^ 64 := o4.1
    have lt2 : (sideLay c.a l).mu < 2 ^ 64 := b4.2 ▸ wordOf_lt_pow _ _ 8
    have bt : ∀ t < 3, word d.dmem (bf c.m0 (1720 + 64 * l + 8 * t)) = limbX (sideBeta s.beta l) t := fun t ht ↦ by
      rw [← bf_off]
      exact value_word b7 ht
    rw [E_words]
    interval_cases l
    · exact ⟨cutG_ptr hW (o := 1680) (by decide) b1, cutG_word hW (o := 1688) (by decide) b2 lt1, cutG_ptr hW (o := 1704) (by decide) b5, cutG_word hW (o := 1712) (by decide) b6 (by decide),
        by
          show _ = wordsBytes [cutG (headWs 0) (here c.m0 d) 61, cutG (headWs 0) (here c.m0 d) 62, cutG (headWs 0) (here c.m0 d) 63]
          rw [cutG_at hW (o := 1720) (j := 61) (by decide), cutG_at hW (o := 1728) (j := 62) (by decide), cutG_at hW (o := 1736) (j := 63) (by decide), ← bt 0 (by decide), ← bt 1 (by decide), ← bt 2 (by decide)],
        cutG_word hW (o := 1312) (by decide) (fu o4) lt1, cutG_word hW (o := 1320) (by decide) b4 lt2, cutG_ptr hW (o := 1896) (by decide) (fu f3)⟩
    · exact ⟨cutG_ptr hW (o := 1744) (by decide) b1, cutG_word hW (o := 1752) (by decide) b2 lt1, cutG_ptr hW (o := 1768) (by decide) b5, cutG_word hW (o := 1776) (by decide) b6 (by decide),
        by
          show _ = wordsBytes [cutG (headWs 0) (here c.m0 d) 68, cutG (headWs 0) (here c.m0 d) 69, cutG (headWs 0) (here c.m0 d) 70]
          rw [cutG_at hW (o := 1784) (j := 68) (by decide), cutG_at hW (o := 1792) (j := 69) (by decide), cutG_at hW (o := 1800) (j := 70) (by decide), ← bt 0 (by decide), ← bt 1 (by decide), ← bt 2 (by decide)],
        cutG_word hW (o := 1344) (by decide) (fu o4) lt1, cutG_word hW (o := 1352) (by decide) b4 lt2, cutG_ptr hW (o := 1920) (by decide) (fu f3)⟩
    · exact ⟨cutG_ptr hW (o := 1808) (by decide) b1, cutG_word hW (o := 1816) (by decide) b2 lt1, cutG_ptr hW (o := 1832) (by decide) b5, cutG_word hW (o := 1840) (by decide) b6 (by decide),
        by
          show _ = wordsBytes [cutG (headWs 0) (here c.m0 d) 75, cutG (headWs 0) (here c.m0 d) 76, cutG (headWs 0) (here c.m0 d) 77]
          rw [cutG_at hW (o := 1848) (j := 75) (by decide), cutG_at hW (o := 1856) (j := 76) (by decide), cutG_at hW (o := 1864) (j := 77) (by decide), ← bt 0 (by decide), ← bt 1 (by decide), ← bt 2 (by decide)],
        cutG_word hW (o := 1376) (by decide) (fu o4) lt1, cutG_word hW (o := 1384) (by decide) b4 lt2, cutG_ptr hW (o := 1944) (by decide) (fu f3)⟩
  · refine BitVec.eq_of_toNat_eq ?_
    rw [cutG_word hW (o := 248) (by decide) (fu S.claims.1.2) (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · exact BitVec.eq_of_toNat_eq (cutG_word hW (o := 264) (by decide) (fu c4) (by decide))

omit [Kraken.Labels] in
theorem sidesAt_walked {a : BalanceArgs} {sp0 : Sponge} {fs : List (Array BusForm)} {cs : List ColumnClaim} (h : transcriptRun (sidesAt a 0) sp0 = some ((s, fs, cs), sp, bytes)) : transcriptRun (busAt a.L a.colsA 1) sp0 = some (s, sp, bytes) := by
  have e : sidesAt a 0 = (busAt a.L a.colsA 1).bind fun s ↦ .ret (s, [], []) := rfl
  rw [e] at h
  obtain ⟨x, hx, h1⟩ := run_ret h
  rw [hx, show s = x from congrArg Prod.fst h1]

/-- The point's buffer is not empty. -/
theorem AtSide.point_pos (hE : AtEntry c) (h : AtSide c 0 F z Fs Cs pv s [] [] sp bytes σ' lines d) : 0 < z.2 := by
  have h1 := (vec_cap h.side.point.1).2.1
  have h2 := (hE.busAt_length (l := 1) (by decide) (sidesAt_walked h.side.walked)).2.2 le_rfl
  have h3 := hE.depth_pos
  omega

/-- The blocks of the parts before, by the function's names. -/
theorem AtSide.live_blocks (hE : AtEntry c) (h : AtSide c 0 F z Fs Cs pv s [] [] sp bytes σ' lines d) :
    liveB c.a (headG c d) = (F.cw, 384) :: (F.w, 384) :: (F.pub, 256) :: ((List.range 3).flatMap fun l ↦ vb 8 (F.offs l, (sideBlks c.a l).length)) ++ vb 24 z := by
  obtain ⟨⟨n1, n2, n3, n4, n5, n6⟩, -⟩ := h.named
  have hz := h.point_pos hE
  have hlen : ∀ l < 3, ((lays c.a).getD l ⟨0, []⟩).offsets.length = (sideBlks c.a l).length := fun l hl ↦ by
    obtain ⟨⟨_, -, -, h16, -⟩, -⟩ := (h.side.words0.offs l hl).2
    exact usize_eq h16 (vec_cap (h.side.words0.offs l hl).1).2.2.2
  have e : (List.range 3).flatMap (fun l ↦ vb 8 (F.offs l, (sideBlks c.a l).length)) = [(F.offs 0, 8 * (sideBlks c.a 0).length), (F.offs 1, 8 * (sideBlks c.a 1).length), (F.offs 2, 8 * (sideBlks c.a 2).length)] := by
    show vb 8 (F.offs 0, _) ++ (vb 8 (F.offs 1, _) ++ (vb 8 (F.offs 2, _) ++ [])) = _
    rw [vb_of_pos (b := (F.offs 0, _)) (hE.side_pos (by decide)), vb_of_pos (b := (F.offs 1, _)) (hE.side_pos (by decide)), vb_of_pos (b := (F.offs 2, _)) (hE.side_pos (by decide))]
    rfl
  rw [e, vb_of_pos hz]
  show [(headG c d 33, 384), (headG c d 37, 384), (headG c d 38, 256), (headG c d 43, 8 * ((lays c.a).getD 0 ⟨0, []⟩).offsets.length), (headG c d 47, 8 * ((lays c.a).getD 1 ⟨0, []⟩).offsets.length),
    (headG c d 51, 8 * ((lays c.a).getD 2 ⟨0, []⟩).offsets.length), (headG c d 55, 24 * (headG c d 54).toNat)] = _
  rw [n1, n2, n3, n4 0 (by decide), n4 1 (by decide), n4 2 (by decide), n5, n6, hlen 0 (by decide), hlen 1 (by decide), hlen 2 (by decide)]
  rfl

/-- **The blocks that the function holds at the loop's head**, as the loop counts them. -/
theorem AtSide.blocks (hE : AtEntry c) (h : AtSide c 0 F z Fs Cs pv s [] [] sp bytes σ' lines d) :
    Body c σ' lines (psBlocks c pv ++ (noW (headG c d) ++ claimsW (headG c d) ++ formBlocks Fs 3 ++ liveB c.a (headG c d))) 0 d := by
  obtain ⟨-, -, -, -, c1, c2, c3, -⟩ := h.named
  have hc : claimsW (headG c d) = vb 56 Cs.buf := by
    unfold claimsW vb
    rw [c1, c3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    by_cases h0 : Cs.buf.2 = 0
    · simp [h0]
    · rw [ite_eq_right h0, ite_eq_right fun hx ↦ h0 (by have := congrArg BitVec.toNat hx; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this)]
  have hl := h.live_blocks hE
  refine h.side.body.permTo ?_
  rw [hc, hl]
  have e : Cs.blocks [] = vb 56 Cs.buf := List.append_nil _
  rw [e]
  refine List.perm_iff_count.mpr fun b ↦ ?_
  simp only [noW, Fix.blocks, Fix.blocks0, List.count_append, List.count_cons, List.count_nil]
  omega

omit [Kraken.Labels] in
/-- **A side to come has the forms of `BusForm::new`.** -/
theorem sideOk_of {d : DataMem} {L : List (BitVec 64 × Nat)} {p : BitVec 64} {B : FormBufs} (h : FormsAt d p B forms0) (hu : ∀ t (h : t < forms0.size), B.prods t = (8#64, 0) ∧ (B.coeffs t).2 = forms0[t].coeffs.size) (h16 : B.buf.toNat % 16 = 0) (hL : ∀ b ∈ B.blocks, b ∈ L) :
    Forms.SideOk d L B.buf := by
  obtain ⟨-, -, -, h4⟩ := h
  refine ⟨hL _ List.mem_cons_self, h16, fun t ht ↦ ?_⟩
  have ht' : t < forms0.size := ht
  obtain ⟨u1, u2⟩ := hu t ht'
  obtain ⟨g1, g2, g3, -, g5⟩ := h4 t ht'
  have hs : forms0[t].coeffs.size = Forms.wd t := by rw [forms0_get ht']; simp [BusForm.new]
  have hp : forms0[t].prods.length = 0 := by rw [forms0_get ht']; rfl
  have hk : forms0[t].constant = 0 := by rw [forms0_get ht']; rfl
  have hl : forms0[t].coeffs.toList = List.replicate (Forms.wd t) 0 := by rw [forms0_get ht']; simp [BusForm.new]
  rw [hs] at u2 g1
  have hw := (wd_range ht).1
  have e : ∀ x k, off (off B.buf x) k = off B.buf (x + k) := fun x k ↦ by rw [off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
  obtain ⟨⟨cap, f0, f8, f16, -, -, n0, n8⟩, c0⟩ := g1
  obtain ⟨⟨cap', p0, p8, p16, -⟩, c1⟩ := g3
  rw [u1] at p8 c1
  rw [hp] at p16
  rw [u2] at c0
  simp only [e] at f8 f16 p8 p16 c1 g5
  refine ⟨(B.coeffs t).1, ⟨hL _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht, List.mem_append_left _ ?_⟩)), n0, n8, ?_⟩, c0, f8, f16, c1, p8, fun j hj ↦ ?_⟩
  · rw [vb_of_pos (by omega), u2]
    exact List.mem_singleton_self _
  · have := g2.2
    rwa [hl, flatMap_zero] at this
  · rcases j with _ | j
    · exact p16
    · rw [hk, zero_toBytes] at g5
      refine ⟨by decide, fun i hi ↦ ?_⟩
      have hi' : i < 8 := by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi
      have := g5 (8 * j + i) (by rw [List.length_replicate]; omega)
      rw [List.getElem_replicate] at this
      rw [show off B.buf (72 * t + 40 + 8 * (j + 1)) + BitVec.ofNat 64 i = off B.buf (72 * t + 48) + BitVec.ofNat 64 (8 * j + i) by
        rw [off, off, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 2; omega, this]
      interval_cases i <;> rfl

/-- The data of the parts before, at the loop's head. -/
theorem AtSide.static (hE : AtEntry c) (h : AtSide c 0 F z Fs Cs pv s [] [] sp bytes σ' lines d) : StaticAt c.a (here c.m0 d) s.w s.beta s.point (headG c d) d.dmem := by
  obtain ⟨⟨n1, n2, n3, n4, n5, n6⟩, n7, n8, n9, -⟩ := h.named
  have S := h.side
  have hrun := hE.busAt_length (l := 1) (by decide) (sidesAt_walked S.walked)
  have hin := hE.call.inputs.inputsAt
  have hpl : pubLen c.a = 2 ^ c.a.L.logBytecode := by
    have hl := hE.call.inputs.len
    have h16 : 2 ^ busBits = 16 := rfl
    rw [h16, Nat.mul_comm] at hl
    unfold pubLen
    rw [Nat.shiftRight_eq_div_pow, h16]
    omega
  refine ⟨⟨by rw [n5]; exact S.point.2, n7, by rw [n6]; exact (vec_cap S.point.1).2.1, (hrun.2.2 le_rfl).trans (push_mu c.a).symm⟩, ⟨by rw [n2]; exact (S.sides.weights 0 (by decide)).2.2.1, hrun.2.1⟩, fun l hl ↦ ?_, n8, by
    rw [n3]
    have := S.words0.pubAt.1
    rwa [show (pubCols c.a).length = 16 by simp [pubCols, ProverAsm.Model.Bus.Leaves.publicCols, busBits]] at this, fun j hj ↦ ?_⟩
  · obtain ⟨g1, g2, g3, g4, g5, g6, g7, -⟩ := n9 l hl
    obtain ⟨-, -, w3, w4⟩ := S.sides.weights l hl
    obtain ⟨v1, v2⟩ := S.words0.offs l hl
    have ho : ((lays c.a).getD l ⟨0, []⟩).offsets.length = (sideBlks c.a l).length := by
      obtain ⟨⟨_, -, -, h16, -⟩, -⟩ := v2
      exact usize_eq h16 (vec_cap v1).2.2.2
    refine ⟨?_, ?_, by rw [g3]; exact w3, by rw [g4, w4], g5, by rw [n4 l hl]; exact v2.2, by rw [g6, ho], g7⟩
    · rw [g1]
      interval_cases l <;> rfl
    · rw [g2]
      interval_cases l
      · exact hin.2.1.symm
      · exact hin.2.2.2.1.symm
      · show _ = ProverAsm.Statement.Commit.X64.stackArg (here c.m0 d) 1
        rw [S.body.stackArg hE (by decide) (by decide)]
        exact hin.2.2.2.2.2.1.symm
  · obtain ⟨p1, p2⟩ := pub_entry hE S.words0 (j := j) hj
    rw [n3, hpl]
    refine ⟨?_, p2⟩
    have hw := hE.bytecode_in.1
    have hc := (hE.col_len (j := j) hj).2
    have hpos := Nat.two_pow_pos c.a.L.logBytecode
    unfold NoWrap at hw
    have e : (colPtr c j).toNat = pubAddr c.a (here c.m0 d) j := by
      have h1 : (colPtr c j).toNat = (BitVec.ofNat 64 (ProverAsm.Statement.Commit.X64.stackArg c.m0 4)).toNat + 8 * (j * 2 ^ c.a.L.logBytecode) := toNat_add_ofNat _ _ (by omega)
      have hlt : ProverAsm.Statement.Commit.X64.stackArg c.m0 4 < 2 ^ 64 := wordOf_lt_pow _ _ 8
      rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      unfold pubAddr
      rw [S.body.stackArg hE (by decide) (by decide), hpl]
    rwa [← e]

end

/-- The words of the loop's head that are no ghosts. -/
theorem headWs_rest : ∀ w ∈ headWs 0, (∀ j, w.v ≠ .var j) → w = slotW 1288 (.ptr 1 0) ∨ (∃ l < 3, w = slotW (1696 + 64 * l) (.ptr 0 (1304 + 32 * l : Nat))) ∨ (∃ l < 3, w = slotW (1888 + 24 * l) (.lit 6) ∨ w = slotW (1904 + 24 * l) (.lit 6)) ∨
    w = slotW 224 (.lit 0) ∨ w = slotW 1088 (.lit 0) := by
  have h : ∀ w ∈ headWs 0, (match w.v with | .var _ => true | _ => false) = true ∨ w = slotW 1288 (.ptr 1 0) ∨ (∃ l < 3, w = slotW (1696 + 64 * l) (.ptr 0 (1304 + 32 * l : Nat))) ∨ (∃ l < 3, w = slotW (1888 + 24 * l) (.lit 6) ∨ w = slotW (1904 + 24 * l) (.lit 6)) ∨
    w = slotW 224 (.lit 0) ∨ w = slotW 1088 (.lit 0) := by decide +kernel
  intro w hw hv
  refine (h w hw).resolve_left fun hx ↦ ?_
  cases e : w.v <;> rw [e] at hx <;> first | exact absurd hx Bool.false_ne_true | exact hv _ e

section
variable [Host] {k : Nat} {c : Call} {F : Fix} {z : BitVec 64 × Nat} {Fs : Nat → FormBufs} {Cs : ClaimBufs} {pv : VecHdr} {s : BusState} {sp : Sponge} {bytes : List UInt8} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {st : MachineState}

omit [Host] in
/-- **The loop's head is its origin.** -/
theorem AtSide.loopFrom [Kraken.Labels] {d : MachineData} (hE : AtEntry c) (h : AtSide c 0 F z Fs Cs pv s [] [] sp bytes σ' lines d) : LoopFrom c ⟨c.a.ps.sponge, c.a.ps.proof, headG c d⟩ := by
  obtain ⟨n0, -, -, n9, -⟩ := h.named
  have hb := h.blocks hE
  have hk := hb.call
  refine ⟨rfl, rfl, fun i hi j hj he ↦ ?_, fun l hl ↦ ?_⟩
  · have hnd := Whir.Open.own_nodup hk
    have hnd := (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).2.1
    have mem : ∀ j ∈ liveGhosts, (headG c d j, liveN c.a (headG c d) j) ∈ liveB c.a (headG c d) := fun j hj ↦ List.mem_map.mpr ⟨j, hj, rfl⟩
    have own : ∀ b ∈ liveB c.a (headG c d), b ∈ psBlocks c pv ++ (noW (headG c d) ++ claimsW (headG c d) ++ formBlocks Fs 3 ++ liveB c.a (headG c d)) := fun b hb ↦ List.mem_append_right _ (List.mem_append_right _ hb)
    have self : ∀ b ∈ liveB c.a (headG c d), InRange b.1 b.2 b.1 := fun b hb ↦ by
      have hl := own_live hk (own b hb)
      show (b.1 - b.1).toNat < b.2
      rw [BitVec.sub_self]
      exact hl.2.2.2.2.1
    have e := Whir.Open.own_eq hk (own _ (mem i hi)) (own _ (mem j hj)) (self _ (mem i hi)) (by rw [show headG c d i = headG c d j from he]; exact self _ (mem j hj))
    exact List.inj_on_of_nodup_map hnd hi hj e
  · show headG c d (59 + 7 * l) = headG c d _
    rw [(n9 l hl).2.2.1]
    unfold Fix.sideW
    split
    · exact n0.cw.symm
    · exact n0.w.symm

/-- The walks' facts at the loop's head. -/
theorem AtSide.loopFacts (hE : AtEntry c) (hS : fsz ≤ c.S) (h : AtSide c 0 F z Fs Cs pv s [] [] sp bytes σ' lines st.data) :
    PDec c.rt c.S (countRt (noW (headG c st.data) ++ claimsW (headG c st.data) ++ formBlocks Fs 3 ++ liveB c.a (headG c st.data)) σ') (here c.m0 st.data) (sentArgs c.a pv sp bytes) ⟨c.a.ps.sponge, c.a.ps.proof, headG c st.data⟩ 0 (headG c st.data) st.data := by
  have hW := headWs_framed 0 (by decide)
  have S := h.side
  have hb := h.blocks hE
  have hin := hb.enter hE S.sent (Counts.all hb)
  obtain ⟨n0, -, -, n9, c1, c2, c3, c4⟩ := h.named
  have hla := hb.call.la
  have h17 : headG c st.data 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := cutG_base hW
  have h5 : headG c st.data 5 = reg c.m0 .rdi := cutG_result hW
  have hL : ∀ l < 3, ∀ b ∈ (Fs l).blocks, b ∈ formBlocks Fs 3 := fun l hl b hx ↦ formBlocks_mem hl b hx
  have h16 : ∀ l < 3, (Fs l).buf.toNat % 16 = 0 := fun l hl ↦ (h.unused l hl (Nat.zero_le _)).1
  have hforms : ∀ l < 3, FormsAt st.data.dmem (bf c.m0 (1888 + 24 * l)) (Fs l) forms0 := fun l hl ↦ by
    have := S.forms l hl
    rwa [ite_eq_right (Nat.not_lt_zero l)] at this
  have hside : ∀ l < 3, Forms.SideOk st.data.dmem (formBlocks Fs 3) (headG c st.data (78 + l)) := fun l hl ↦ by
    rw [(n9 l hl).2.2.2.2.2.2.2]
    exact sideOk_of (hforms l hl) (h.unused l hl (Nat.zero_le _)).2 (h16 l hl) (hL l hl)
  refine hb.loopFacts (W := noW) (C := claimsW) (O := noObs) (L := formBlocks Fs 3) (w := s.w) (beta := s.beta) (zeta := s.point) (sp := sp) (sp' := sp) (bytes := bytes) (bytes' := []) (fs := []) (cs := []) hE (h.loopFrom hE) S.sent (by
    show 48 ≤ c.S
    have : fsz = 2464 := rfl
    omega) (cutG_args hW) (fun _ _ ↦ rfl) ?_ (prefix_run (sidesAt_walked S.walked)) (h.static hE) rfl rfl (List.append_nil _).symm ?_ (fun l hl ↦ absurd hl (Nat.not_lt_zero _)) (fun l _ hl ↦ hside l hl) ?_ fun _ ↦ hside 0 (by decide)
  · have := Forms.args_ofNat hin (cutG_args hW) (k := 7) (by decide)
    rw [hb.stackArg hE (by decide) (by decide)] at this
    exact this
  · refine ⟨by rw [c4]; rfl, Nat.zero_le _, .inl rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero _), fun h0 ↦ ?_⟩
    rw [c3]
    refine h.dangling ?_
    rw [c1] at h0
    have := congrArg BitVec.toNat h0
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  · refine ⟨Fs, fun _ ↦ 0, by simp [pointBlocks], fun l hl ↦ ⟨(n9 l hl).2.2.2.2.2.2.2.symm, fun t ht ↦ ?_⟩, fun i hi ↦ absurd hi (Nat.not_lt_zero _), fun l hl ↦ by rw [(n9 l hl).2.2.2.2.2.2.2]; exact h16 l hl, by rw [c3]; exact S.claims.1.1.choose_spec.2.2.2.2.2.2⟩
    rw [(n9 l hl).2.2.2.2.2.2.2]
    obtain ⟨g1, -, g3, -⟩ := (hforms l hl).2.2.2 t ht
    refine ⟨⟨g1.2, (vec_cap g1).2.2.1⟩, ?_⟩
    have e : off (Fs l).buf (72 * t + 24) = off (off (Fs l).buf (72 * t)) 24 := by rw [off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e]
    exact ⟨g3.2, (vec_cap g3).2.2.1⟩

/-- **The loop's head is a cut of its walks** over the present memory as the entry. -/
theorem AtSide.loopStart (hE : AtEntry c) (hS : fsz ≤ c.S) (h : AtSide c 0 F z Fs Cs pv s [] [] sp bytes σ' lines st.data) (hpc : st.pc = Host.addrOf (k + 4805)) :
    Over k c (cD 0) (fun σ m a ↦ PDec c.rt c.S σ m a ⟨c.a.ps.sponge, c.a.ps.proof, headG c st.data⟩ 0) st := by
  have hW := headWs_framed 0 (by decide)
  have S := h.side
  have hb := h.blocks hE
  have hin := hb.enter hE S.sent (Counts.all hb)
  obtain ⟨n0, -, -, n9, c1, c2, c3, c4⟩ := h.named
  have hla := hb.call.la
  have h17 : headG c st.data 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := cutG_base hW
  have h5 : headG c st.data 5 = reg c.m0 .rdi := cutG_result hW
  have hL : ∀ l < 3, ∀ b ∈ (Fs l).blocks, b ∈ formBlocks Fs 3 := fun l hl b hx ↦ formBlocks_mem hl b hx
  have h16 : ∀ l < 3, (Fs l).buf.toNat % 16 = 0 := fun l hl ↦ (h.unused l hl (Nat.zero_le _)).1
  have hforms : ∀ l < 3, FormsAt st.data.dmem (bf c.m0 (1888 + 24 * l)) (Fs l) forms0 := fun l hl ↦ by
    have := S.forms l hl
    rwa [ite_eq_right (Nat.not_lt_zero l)] at this
  have hside : ∀ l < 3, Forms.SideOk st.data.dmem (formBlocks Fs 3) (headG c st.data (78 + l)) := fun l hl ↦ by
    rw [(n9 l hl).2.2.2.2.2.2.2]
    exact sideOk_of (hforms l hl) (h.unused l hl (Nat.zero_le _)).2 (h16 l hl) (hL l hl)
  have hbd : ∀ q ∈ (cD 0).bounds, (q.1.eval ((cD 0).envAt k (headG c st.data) st.data)).toNat < q.2 := fun q hq ↦ alignD_ok hin hS (Decompose.region0 (c := cD 0) rfl h17) q hq
  have hv : ∀ w ∈ headWs 0, (∀ j, w.v ≠ .var j) → ∀ i < 8, st.data.dmem.get? (rspOf c.m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 (w.off + i)) = some (Sym.byteOf (w.v.eval ((cD 0).envAt k (headG c st.data) st.data)) i) := fun w hw hv i hi ↦ by
    have hb0 : ((cD 0).envAt k (headG c st.data) st.data).base 0 = rspOf c.m0 - BitVec.ofNat 64 fsz := h17
    have hb1 : ((cD 0).envAt k (headG c st.data) st.data).base 1 = reg c.m0 .rdi := h5
    have f6 : ∀ l < 3, FW c st.data (1888 + 24 * l) 6 ∧ FW c st.data (1904 + 24 * l) 6 := fun l hl ↦ by
      obtain ⟨-, -, -, f4⟩ := vec_cap (hforms l hl).1
      rw [bf_off] at f4
      exact ⟨ProverAsm.Bus.X64.wordAt_of_usizeAt (hforms l hl).1.2, by rw [show 1904 + 24 * l = 1888 + 24 * l + 16 by omega]; exact ProverAsm.Bus.X64.wordAt_of_usizeAt f4⟩
    rcases headWs_rest w hw hv with rfl | ⟨l, hl, rfl⟩ | ⟨l, hl, rfl | rfl⟩ | rfl | rfl
    · refine fw_bytes S.words0.out ?_ i hi
      show (((cD 0).envAt k (headG c st.data) st.data).base 1 + 0#64).toNat = _
      rw [hb1, BitVec.add_zero]
    · refine fw_bytes (S.sides.layout l hl).1 (congrArg BitVec.toNat ?_) i hi
      show ((cD 0).envAt k (headG c st.data) st.data).base 0 + BitVec.ofInt 64 ((1304 + 32 * l : Nat) : Int) = _
      rw [hb0, BitVec.ofInt_natCast, show 1304 + 32 * l = 1296 + 32 * l + 8 by omega, bf_slot]
    · exact fw_bytes (f6 l hl).1 rfl i hi
    · exact fw_bytes (f6 l hl).2 rfl i hi
    · exact fw_bytes h.offset rfl i hi
    · exact fw_bytes h.index rfl i hi
  have hf := h.loopFacts hE hS
  have hcut := hb.at2 (C := cD 0) (P := PDec c.rt c.S (countRt (noW (headG c st.data) ++ claimsW (headG c st.data) ++ formBlocks Fs 3 ++ liveB c.a (headG c st.data)) σ') (here c.m0 st.data) (sentArgs c.a pv sp bytes) ⟨c.a.ps.sponge, c.a.ps.proof, headG c st.data⟩ 0)
    (rel := rtRel (widen (sentArgs c.a pv sp bytes) (countRt (noW (headG c st.data) ++ claimsW (headG c st.data) ++ formBlocks Fs 3 ++ liveB c.a (headG c st.data)) σ')).own) hE S.sent (Counts.all hb) hS hW hpc rfl rfl rfl (cD_words 0) rfl rfl rfl hbd hv hf
  exact ⟨st.data, σ', lines, _, pv, sp, bytes, hb, S.sent, headG c st.data, hcut⟩

end

#guard_axioms AtSide.loopStart

end

end ProverAsm.Bus.X64.Balance.CutState
