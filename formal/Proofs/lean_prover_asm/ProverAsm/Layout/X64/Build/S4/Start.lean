module

public import ProverAsm.Layout.X64.Build.S4.Bytes
public import ProverAsm.Layout.X64.Build.D3.Join
public import ProverAsm.Runtime.Sites.BlocksLink

/-!
# The tables' fills (S4): the start (2009)

- `decode_blocks`: the inputs of `witness::run` are the steps' lanes. `col_word`: a word of its column is a slot of
  the
  states that `place` writes in the model.
- `place_mem`: the model's buffers after `place` in memory, once the column is written.
- `blocks_pos`: each block of the witness has a byte. `stay_words`: the frame's words that D3's site does not write.
- `padV_of`: the padding block's lanes are a block of S4's own.
- `start_at`: from D3's end (`At2009`) to S4's first cut, or the state is a stop.
-/

namespace ProverAsm.Layout.X64.Build.S4

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover.KeccakGkr
open ProverAsm.Model.Witness.Columns
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.D2 ProverAsm.Layout.X64.Build.S3
open ProverAsm.Layout.X64.Build.Disp ProverAsm.Layout.X64.Build.Back

set_option Elab.async false

/-- A frame's word that D3's site keeps: its value reads no memory, its bytes are none that the site writes. -/
@[expose] public def stayW (w : Write) : Bool :=
  w.r == 0 && flat w.v && decide (8 ≤ w.off) && decide (w.off + w.n ≤ 2896) &&
    D3.wr3.all fun x ↦ decide (w.off + w.n ≤ x.1 + 8) || decide (x.1 + x.2 + 8 ≤ w.off)

public section

theorem stay_ok : (wBack ++ wS).all stayW = true := by decide +kernel

theorem stay_mem {w : Write} (hw : w ∈ wBack ++ wS) : w ∈ c1856.words :=
  (List.mem_append.1 hw).elim (fun h ↦ (List.mem_filter.1 h).1) fun h ↦ (List.mem_filter.1 h).1

theorem c1856_move : moveOk { c1856 with words := statW c1856.words } chgL = true := by decide +kernel

theorem c1856_ro : 0 ∉ c1856.ro ∧ 4 ∉ c1856.ro := by decide +kernel

theorem mem_r14 : (⟨0, 232, 8, .var 12⟩ : Write) ∈ c1856.words := by decide +kernel

theorem mem_r15 : (⟨0, 168, 8, .var 206⟩ : Write) ∈ c1856.words := by decide +kernel

/-! ## The model -/

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
/-- **The inputs that `witness::run` reads are the steps' lanes.** -/
theorem decode_blocks {buf : BitVec 64} {blocks : Array (Vector UInt64 25)} {d m : DataMem}
    (hw : ∀ x (h : x < blocks.size), ∀ l (hl : l < 25), WordAt m (off buf (200 * x + 8 * l)) 8 (blocks[x][l]).toNat)
    (hs : ∀ i < 200 * blocks.size, d.get? (buf + BitVec.ofNat 64 i) = m.get? (buf + BitVec.ofNat 64 i)) :
    decodeInputs buf blocks.size d = blocks := by
  unfold decodeInputs
  refine Array.ext (by simp) fun x h1 h2 ↦ ?_
  rw [Array.getElem_ofFn]
  refine Vector.ext fun l hl ↦ ?_
  rw [Vector.getElem_ofFn]
  have hx := (hw x h2 l hl).2
  have e : wordOf d (buf + BitVec.ofNat 64 (8 * (25 * x + l))) 8 = (blocks[x][l]).toNat := by
    rw [← hx, off, show 200 * x + 8 * l = 8 * (25 * x + l) by omega]
    refine wordOf_congr fun i hi ↦ ?_
    rw [add_ofNat_add]
    exact hs _ (by omega)
  show UInt64.ofNat (wordOf d (buf + BitVec.ofNat 64 (8 * (25 * x + l))) 8) = _
  rw [e, UInt64.ofNat_toNat]

omit [Kraken.Labels] in
/-- **A word of `witness::run`'s column** is the slot that `place` writes. -/
theorem col_word {L : Nat} (hL : 9 ≤ L) (hfit : 8 * (50 * 2 ^ L) ≤ 2 ^ 64) {col : BitVec 64}
    {blocks : Array (Vector UInt64 25)} {d : DataMem}
    (hc : ∀ q, InRange col (8 * (50 * 2 ^ L)) q → d.get? q = some (runVal ⟨L, 12⟩ col blocks q))
    {x k : Nat} (hx : x < 2 ^ L) (hk : k < qkeccakSlots) :
    WordAt d (col + BitVec.ofNat 64 (8 * (k * 2 ^ L + x))) 8 (kWord (stateSlotsAt blocks x)[k]).toNat := by
  have hv : (⟨L, 12⟩ : ProverAsm.Model.KeccakGkr.Witness.Shape).Valid :=
    ⟨hL, by show 0 < 12; decide, by show 12 ∣ 24; decide⟩
  have hk50 : k < 50 := by rw [← qkeccakSlots_eq]; exact hk
  have hlt : k * 2 ^ L + x < 50 * 2 ^ L := by
    have := Nat.mul_le_mul_right (2 ^ L) (show k + 1 ≤ 50 by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  generalize hf : ProverAsm.Model.KeccakGkr.Witness.writeCommitted ⟨L, 12⟩ blocks (fun _ ↦ 0) 0 (fun _ ↦ 0) = f
  have e : K.ofLane (f (k * 2 ^ L + x)) = (stateSlotsAt blocks x)[k] :=
    stateSlotsAt_of_col blocks (2 ^ L) 50 12 f qkeccakSlots_eq.symm keccakDepth_eq.symm (fun {s x} hs hx ↦ by
      rw [← hf]
      exact ProverAsm.Model.KeccakGkr.Witness.writeCommitted_col hv _ _ _
        (show s < 25 * (24 / 12) by omega) hx) hx hk
  have ek : kWord (stateSlotsAt blocks x)[k] = (f (k * 2 ^ L + x)).toBitVec := by rw [← e]; rfl
  have hw : WordAt d (col + BitVec.ofNat 64 (8 * (k * 2 ^ L + x))) 8 (f (k * 2 ^ L + x)).toBitVec.toNat := by
    refine wordAt_of_digits (BitVec.isLt _) fun i hi ↦ ?_
    have hoff := toNat_add_ofNat_sub col (x := 8 * (k * 2 ^ L + x) + i) (by omega)
    have hin : InRange col (8 * (50 * 2 ^ L)) (col + BitVec.ofNat 64 (8 * (k * 2 ^ L + x) + i)) := by
      unfold InRange; rw [hoff]; omega
    rw [add_ofNat_add, hc _ hin, runVal, hf, wordByte, hoff, show (8 * (k * 2 ^ L + x) + i) / 8 = k * 2 ^ L + x by
      omega,
      show (8 * (k * 2 ^ L + x) + i) % 8 = i by omega, Runtime.byteOf]
  exact (congrArg (fun w : BitVec 64 ↦ WordAt d (col + BitVec.ofNat 64 (8 * (k * 2 ^ L + x))) 8 w.toNat) ek).mpr hw

variable {σ0 σ σ' : RtState} {m0 d d' : MachineData} {a : BuildArgs} {g : Nat → BitVec 64} {ba : BufAddrs}
  {b bP : Bufs} {wins W : Array Win} {n L : Nat}

/-- **`place` in memory**: `q_keccak`'s window written with the steps' slots, every other byte of the buffers as
before. -/
theorem place_mem (hb : BufMem σ0 m0 a g ba b W σ d)
    (hsp : splitStack (bufs0 n (stepsOf a)) a.stackLayout.placements = some (b, wins))
    (hst : stepsOf a = 2 ^ L) (h9 : 9 ≤ L) (hsz : a.blocks.size = a.trace.keccak.size)
    (hlog : nStepsLog a.blocks.size = L) (h5 : qkeccakSlots * stepsOf a ≤ (wins.getD 5 Win.empty).len)
    {col : BitVec 64} (hcol : col = ba.q + BitVec.ofNat 64 (8 * (wins.getD 5 Win.empty).off))
    (hc : ∀ q, InRange col (8 * (50 * 2 ^ L)) q → d'.dmem.get? q = some (runVal ⟨L, 12⟩ col a.blocks q))
    (hs : ∀ x ∈ blocksE g ba b, ∀ q, InRange x.1 x.2 q → ¬ InRange col (8 * (50 * 2 ^ L)) q →
      d'.dmem.get? q = d.dmem.get? q)
    (hla : LiveApart σ' d'.dmem) (hl : ∀ x ∈ blocksE g ba b, 0 < x.2 → x ∈ σ'.live) :
    ∃ bP, place b ⟨(wins.getD 5 Win.empty).buf, (wins.getD 5 Win.empty).off, qkeccakSlots * stepsOf a⟩ a.blocks
        a.trace.keccak.size = some bP ∧ BufMem σ0 m0 a g ba bP W σ' d' ∧ blocksE g ba bP = blocksE g ba b := by
  have hq50 : qkeccakSlots = 50 := qkeccakSlots_eq
  have hn : 2 ^ nStepsLog a.trace.keccak.size = 2 ^ L := by rw [← hsz, hlog]
  obtain ⟨hbuf, hfit⟩ := split_win hsp 5
  rw [show (bufs0 n (stepsOf a)).q.size = n from Array.size_replicate ..] at hfit
  have hqs : b.q.size = n := split_size hsp
  have hw5 : 50 * 2 ^ L ≤ (wins.getD 5 Win.empty).len := by rw [← hst, ← hq50]; exact h5
  have hqm : (ba.q, 8 * b.q.size) ∈ ba.blocks b := List.mem_append_left _ List.mem_cons_self
  have hpos : 0 < 2 ^ L := Nat.two_pow_pos L
  have hfit8 : 8 * (50 * 2 ^ L) ≤ 2 ^ 64 := by
    have h1 : ba.q.toNat + 8 * b.q.size ≤ 2 ^ 64 := (hb.fresh _ (List.mem_append_right
      [gbOf g, (g 98, 864), (g 99, 648),
      (g 173, 16 * nCols)] hqm) (by show 0 < 8 * b.q.size; omega)).2.2.2.1
    omega
  have inq : ∀ q, InRange col (8 * (50 * 2 ^ L)) q → InRange ba.q (8 * b.q.size) q := fun q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    rw [hcol, add_ofNat_add]
    exact inR _ (by omega)
  refine ⟨Nat.fold (2 ^ L) (fun x _ b ↦ placeStep ⟨(wins.getD 5 Win.empty).buf, (wins.getD 5 Win.empty).off,
    qkeccakSlots * stepsOf a⟩ (2 ^ L) (stateSlotsAt a.blocks x) x b) b, ?_, ?_⟩
  · unfold place
    dsimp only
    rw [hn]
    exact ite_eq_left ⟨hsz, by rw [hst]⟩
  have hstage := (place_stage (T := slotK d'.dmem ba) b
    ⟨(wins.getD 5 Win.empty).buf, (wins.getD 5 Win.empty).off, qkeccakSlots * stepsOf a⟩ (2 ^ L)
    (stateSlotsAt a.blocks) fun x hx k hk _ ↦ by
      refine slotK_of ?_
      have := col_word h9 hfit8 hc hx hk
      rw [hcol, add_ofNat_add, ← Nat.mul_add] at this
      rw [hbuf]
      exact this).1
  refine ⟨BufMem.fill hb hstage (Wr := InRange col (8 * (50 * 2 ^ L))) (fun q hq ↦ ⟨_, hqm, inq q hq⟩) ?_ hs hla hl
    fun _ _ ↦ rfl, blocksE_stage hstage g ba⟩
  intro buf p hp i hi hin
  have hplt : p < b.len buf := by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hp
    exact get_lt hv
  have hinb : InRange (ba.at buf) (8 * b.len buf)
      (ba.at buf + BitVec.ofNat 64 (8 * p) + BitVec.ofNat 64 i) := by
    rw [add_ofNat_add]; exact inR _ (by omega)
  have hpw : (ba.blocks b).Pairwise BlockApart :=
    (List.pairwise_append.1 (show ([gbOf g, (g 98, 864), (g 99, 648), (g 173, 16 * nCols)] ++ ba.blocks
      b).Pairwise BlockApart from hb.apart)).2.1
  by_cases hbs : buf = .stack
  · subst hbs
    have hnw : ba.q.toNat + 8 * b.q.size ≤ 2 ^ 64 := by
      have := (hb.fresh _ (List.mem_append_right [gbOf g, (g 98, 864), (g 99, 648), (g 173, 16 * nCols)] hqm)
        (by show 0 < 8 * b.q.size; omega)).2.2.2.1
      exact this
    have hplt : p < b.q.size := hplt
    have hin' : InRange (ba.q + BitVec.ofNat 64 (8 * (wins.getD 5 Win.empty).off)) (8 * (50 * 2 ^ L))
        (ba.q + BitVec.ofNat 64 (8 * p) + BitVec.ofNat 64 i) := by rw [← hcol]; exact hin
    rw [add_ofNat_add, Sym.inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
      toNat_add_ofNat _ _ (by omega)] at hin'
    have := (split_clear hsp).2 5 .stack p ⟨hbuf.symm, by omega, by omega⟩
    rw [this] at hp
    cases hp
  · exact bufs_apart hpw hbs (by omega) (show 0 < b.len .stack by show 0 < b.q.size; omega) hinb (inq _ hin)

end

/-! ## The machine's state -/

section
variable [Host] {Q : BitVec 64 × BitVec 64} {rt₀ rt : Runtime} {S : Nat} {σ0 σ σ1 : RtState} {T : Nat} {cold : Option
    Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches}
  {a : BuildArgs} {cd : Nat} {m0 d : MachineData} {l1 : Nat → BitVec 64 × Nat} {ba : BufAddrs} {b bP : Bufs}
  {wins : Array Win} {g : Nat → BitVec 64} {st : MachineState} {q : BitVec 64}

/-- **Each block of the witness has a byte**: the memory has a cell, so `g_powers`' span is not zero. -/
theorem blocks_pos (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hmem : 0 < a.mem.len)
    {it : BitVec 64} (hB : PB cd it m0 g d) {n : Nat} (hq : 0 < b.q.size) (hs : SameLen (bufs0 n (stepsOf a)) b) :
    ∀ x ∈ blocksE g ba b, 0 < x.2 := by
  have hspan : 0 < a.run.span := Nat.lt_of_le_of_lt (Nat.zero_le _) (BuildPreAt.counts h 0 hmem)
  have hst : 0 < stepsOf a := Nat.two_pow_pos _
  obtain ⟨h1, h2, h3⟩ := hs
  intro x hx
  simp only [blocksE, BufAddrs.blocks, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hx
  rcases hx with rfl | rfl | rfl | rfl | (rfl | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩
  · show 0 < 8 * (g 26).toNat
    rw [span_eq h hB]
    omega
  · show 0 < 864; decide
  · show 0 < 648; decide
  · show 0 < 16 * nCols; decide
  · show 0 < 8 * b.q.size
    omega
  · have hl : (b.words.getD w #[]).size = _ := h1 (.word w)
    rw [h2] at hw
    simp only [bufs0, Array.size_replicate] at hw
    show 0 < 8 * (b.words.getD w #[]).size
    rw [hl]
    simp only [Bufs.len, bufs0, Array.getD_eq_getD_getElem?, Array.getElem?_replicate, hw, ↓reduceIte, Option.getD_some,
      Array.size_replicate]
    omega
  · have hl : (b.inputs.getD w #[]).size = _ := h1 (.input w)
    rw [h3] at hw
    simp only [bufs0, Array.size_replicate] at hw
    show 0 < 8 * (b.inputs.getD w #[]).size
    rw [hl]
    simp only [Bufs.len, bufs0, Array.getD_eq_getD_getElem?, Array.getElem?_replicate, hw, ↓reduceIte, Option.getD_some,
      Array.size_replicate]
    omega

/-- **The padding block's lanes at S4's start**: none, or a block of S4's own. -/
theorem padV_of (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) {L : Nat}
    (hp : Pad3 σ0 T sc m0 a L g σ ba b d) (hbl : blocksE g ba bP = blocksE g ba b)
    (hl : ∀ x ∈ σ.live, (∀ i < T, x ≠ lineBlock (sc.lines i)) → x ∈ σ1.live ∧ ∀ i < T, x ≠ lineBlock (l1 i)) :
    PadV σ0 T sc m0 l1 ba bP σ1 g st.data := by
  rcases hp with ⟨-, h0⟩ | ⟨-, ⟨-, h11⟩, H⟩
  · exact .inl h0
  refine .inr ?_
  rw [h11]
  have hw : blockLanesWords 12 = 25600 := rfl
  have hc := H.cap.1
  rw [hw] at hc
  have hin : InRange (g 207) (8 * (g 206).toNat) (g 207) := by
    unfold InRange; rw [BitVec.sub_self]; show 0 < _; omega
  obtain ⟨h1, h2⟩ := hl _ H.live H.line
  refine ⟨h1, fun hy hn ↦ ?_, H.loose, h2, fun hx ↦ ?_⟩
  · have hla := h.rtPre.2.2.1
    rcases H.loose _ hin with (hx | hx | ⟨i, hi, hx⟩) | ⟨r, hr, -⟩
    · exact absurd hx (by have := hla.1 _ hy 0 (by show 0 < 8 * _; omega); rwa [BitVec.add_zero] at this)
    · have := (hla.2.2 _ hy).1 0 (by show 0 < 8 * _; omega)
      rw [BitVec.add_zero] at this
      exact absurd this (fun hm ↦ unm_none hx hm)
    · have hli : lineBlock (sc.lines i) ∈ σ0.live := (lines0 h i hi).2.1 (Nat.pos_of_ne_zero fun hz ↦ by
        unfold InRange lineBlock at hx
        simp only [hz, Nat.mul_zero, Nat.not_lt_zero] at hx)
      exact (live_disj hla hy hli (fun he ↦ hn (by
        rw [he]; exact List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)) hin hx).elim
    · exact absurd hr List.not_mem_nil
  · rw [hbl] at hx
    exact H.apart _ hx _ hin hin

/-- **From D3's end to S4's first cut**, or a stop. -/
theorem start_at {Stp : MachineState → Prop} (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hL : a.LanesHeld) (hS8 : 8 ≤ S) (hmem : 0 < a.mem.len)
    (hx : At2009 cold Stp Q rt S σ0 T pool wp cell sc a cd tb m0 st) :
    Stp st ∨ ∃ g, AtT cd m0 c2009 (PS4 cold Q rt S σ0 T pool wp cell sc a cd tb m0 0 [] (PadV σ0 T sc m0)) g st := by
  rcases hx with hx | ⟨g, s, hQ, L, σ, σ1, l1, hA, hR, hV, h3, E⟩
  · exact .inl hx
  refine .inr ⟨g, ?_⟩
  obtain ⟨hB, b, wins, w1, w2, w3, w4, σ', ba, P, hb, rfl, hpad⟩ := hV
  have h2888 : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  have hsame := split_same w1
  have hqs : b.q.size = (g 94).toNat := split_size w1
  have hw3 : 50 * 2 ^ L ≤ (wins.getD 5 Win.empty).len := by
    rw [← hR.steps, ← show qkeccakSlots = 50 from qkeccakSlots_eq]; exact w3
  have hq0 : 0 < b.q.size := by
    have h1 := (split_win w1 5).2
    rw [show (bufs0 (g 94).toNat (stepsOf a)).q.size = (g 94).toNat from Array.size_replicate ..] at h1
    have := Nat.two_pow_pos L
    omega
  have hpos := blocks_pos (ba := ba) h hmem hB.base hq0 hsame
  -- the witness's blocks
  have hfr := fun x (hx : x ∈ blocksE g ba b) ↦ hb.fresh x hx (hpos x hx)
  have hkl : ∀ x ∈ blocksE g ba b, x ∈ σ1.live ∧ ∀ i < T, x ≠ lineBlock (l1 i) := fun x hx ↦
    E.live x (hfr x hx).1 fun i hi ↦ fresh_ne h (hfr x hx) (hpos x hx) hi
  have hwr : ∀ {q}, ¬ InRange (rspOf m0) 2888 q →
      ∀ w ∈ D3.wr3, ¬ InRange (rspOf m0 + BitVec.ofNat 64 w.1) w.2 q := fun {q} hq w hw hin ↦ by
    have hle : w.1 + w.2 ≤ 2888 := (by decide : ∀ w ∈ D3.wr3, w.1 + w.2 ≤ 2888) w hw
    obtain ⟨j, hj, rfl⟩ := inRange_eq hin
    rw [add_ofNat_add] at hq
    exact hq (inR _ (by omega))
  have hsm : ∀ x ∈ blocksE g ba b, ∀ q, InRange x.1 x.2 q → ¬ InRange (g 204) (8 * (50 * 2 ^ L)) q →
      st.data.dmem.get? q = s.data.dmem.get? q := fun x hx q hq hc ↦ by
    have ho := (hb.byte hx hq).2.1
    obtain ⟨n1, n2⟩ := loose_nf h hS8 (loose_own (sc := sc) (T := T) (a := a) ho)
    exact E.same q (JobByte.fresh h P (hfr x hx).1 (fun i hi ↦ fresh_ne h (hfr x hx) (hpos x hx) hi) hq
      (looseF_own ho)) hc (fun he ↦ n2 (by rw [he]; simp [InRange])) (hwr n1)
  -- the steps' lanes
  have hinp : decodeInputs a.blocksBuf a.blocks.size s.data.dmem = a.blocks := by
    have hA2 := h.args.2.2.1.2.2.2 hL
    refine decode_blocks hA2.2 fun i hi ↦ ?_
    have hin : InRange a.blocksBuf (200 * a.blocks.size) (a.blocksBuf + BitVec.ofNat 64 i) :=
      inR _ hi
    obtain ⟨⟨cap, c1, c2, c3, c4, -⟩, -⟩ := hA2
    have hcap := h.args.2.2.2.1 hL
    have e : cap = a.blocksCap := (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt c1).2.symm.trans
      (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt hcap).2
    have hlt : (a.blocksBuf + BitVec.ofNat 64 i - a.blocksBuf).toNat < 200 * a.blocks.size := hin
    have h0 : a.blocksCap ≠ 0 := by omega
    have ht : (a.blocksBuf, 200 * a.blocksCap) ∈ a.taken := by simp [BuildArgs.taken, h0]
    have hin' : InRange a.blocksBuf (200 * a.blocksCap) (a.blocksBuf + BitVec.ofNat 64 i) := by
      show (_ - a.blocksBuf).toNat < _; omega
    have hm := (h.rtPre.2.2.1.2.2 _ (taken_live h ht)).1 i (by show i < 200 * a.blocksCap; omega)
    exact (src_byte h hS8 P (r := (a.blocksBuf, 200 * a.blocksCap))
      (by simp only [srcL, List.mem_append]; exact .inl (.inl (.inr ht))) hin' hm
      fun ⟨_, hx, _⟩ ↦ absurd hx List.not_mem_nil).same
  have hcol := fun q hq ↦ (E.column q hq).trans (by rw [hinp])
  obtain ⟨bP, hpl, hbP, hbl⟩ := place_mem hb w1 hR.steps hR.nine hR.size hR.log w3 (by rw [hb.q]; exact w4)
    hcol hsm E.past.rt.1.2.1 fun x hx _ ↦ (hkl x hx).1
  have hgb : ∀ q, InRange (gbOf g).1 (gbOf g).2 q → st.data.dmem.get? q = s.data.dmem.get? q := fun q hq ↦ by
    refine hsm _ List.mem_cons_self q hq fun hc ↦ ?_
    obtain ⟨j, hj, rfl⟩ := inRange_eq hc
    have h1 := (split_win w1 5).2
    rw [show (bufs0 (g 94).toNat (stepsOf a)).q.size = (g 94).toNat from Array.size_replicate ..] at h1
    refine (List.pairwise_cons.1 hb.apart).1 (ba.q, 8 * b.q.size) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_append_left _ List.mem_cons_self)))) _ hq ?_
    rw [w4, ← hb.q, add_ofNat_add]
    exact inR _ (by omega)
  have hSG : SG cold Q rt S σ0 T pool wp cell sc a cd tb m0 0 [] wins bP l1 ba σ1 g st.data :=
    { base := hB.keep (fun _ _ ↦ rfl) (E.df.trans hB.base.1.symm) hgb
      sbuf := hQ
      rows := by rw [hR.lg, ← hR.log, hR.size]
      states := w4
      link := ⟨⟨b, w1, hpl⟩, w2, w3⟩
      past := E.past
      line := fun x hx ↦ (hkl x (hbl ▸ hx)).2
      bufs := by
        unfold fillsTo
        rw [Nat.fold_zero]
        exact hbP }
  -- the cut
  have hreg0 := Fragment.region0 (size := 2888) hA rfl s.data
  have r0 : (c1856.envAt cd g s.data).base 0 = Fragment.fragBase m0 := ProverAsm.Commit.X64.Keep.base0 hA rfl s.data
  have h56 : g 56 = tb + addrOf inTaskDtpoffLabel := hB.base.2.2.2.1
  have wd : ∀ {c : Nat} {v : Sym}, 8 ≤ c → (⟨0, c, 8, v⟩ : Write) ∈ c1856.words →
      BitVec.ofNat 64 (wordOf s.data.dmem (rspOf m0 + BitVec.ofNat 64 (c - 8)) 8) = v.eval (c1856.envAt cd g s.data) :=
    fun {c v} hc hw ↦ by
      have := D1.word_at hA hw r0 rfl
      rw [Fragment.fragBase_add m0 hc] at this
      rw [this.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine AtT.addWords (at_later (PB := PS4 cold Q rt S σ0 T pool wp cell sc a cd tb m0 0 [] (PadV σ0 T sc m0)) (i :=
      2009)
    (ret := 2022) (regs := [(.rsp, .ptr 0 8), (.r13, .var 211), (.r14, progS), (.r15, .var 206)]) h hS8 hA rfl rfl hB
    P E.past (fun _ _ ↦ ⟨id, id⟩) (fun x hx ↦ ?_) c1856_ro c1856_move E.pc (fun p hp ↦ ?_)
    ⟨wins, bP, l1, ba, σ1, hSG, padV_of h hpad hbl E.live⟩) fun w hw i hi ↦ ?_
  · have hx' : x ∈ blocksE g ba bP := by
      simp only [keptB, List.mem_cons, List.not_mem_nil, or_false] at hx
      simp only [blocksE, List.mem_cons]
      tauto
    exact (hbP.fresh x hx' (hpos x (hbl ▸ hx'))).2.2.1
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · show rspOf st.data = (c1856.envAt cd g s.data).base 0 + BitVec.ofInt 64 8
      rw [r0, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, Fragment.fragBase_add m0 (Nat.le_refl 8), E.rsp]
      exact (BitVec.add_zero _).symm
    · exact E.r13.trans (hA.m.regs .r13 (.var 211) rfl)
    · exact E.r14.trans ((wd (c := 232) (by decide) mem_r14).trans (BitVec.add_zero _).symm)
    · exact E.r15.trans (wd (c := 168) (by decide) mem_r15)
  · have hc : w ∈ wBack ++ wS ∨ w = ⟨4, 0, 1, .lit 1⟩ ∨ w = ⟨0, 2200, 8, .lit 18446744073709551615⟩ := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      tauto
    rcases hc with hc | rfl | rfl
    · have hk := List.all_eq_true.1 stay_ok w hc
      simp only [stayW, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hk
      obtain ⟨⟨⟨⟨k0, k1⟩, k2⟩, k3⟩, k4⟩ := hk
      have h1 := hA.m.known w (stay_mem hc) i hi
      rw [eval_flat (E := c1856.envAt cd g s.data) (by exact rfl) (fun _ ↦ by exact rfl) _ k1]
      refine Eq.trans ?_ h1
      show st.data.dmem.get? ((c1856.envAt cd g s.data).base w.r + _) = _
      rw [k0, r0, Fragment.fragBase_add m0 (show 8 ≤ w.off + i by omega)]
      have hin : InRange (rspOf m0) 2888 (rspOf m0 + BitVec.ofNat 64 (w.off + i - 8)) :=
        inR _ (by omega)
      have hf : Fragment.InFrag m0 2888 (rspOf m0 + BitVec.ofNat 64 (w.off + i - 8)) :=
        h.frame.inFrag_iff.2 (by have := (frame_iff h).1 hin; omega)
      refine E.same _ (JobByte.frame h hS8 P hin) (fun hx ↦ ?_) (fun he ↦ ?_) fun x hx hq ↦ ?_
      · exact (loose_off (fr := []) h hS8 (fun _ hb ↦ absurd hb List.not_mem_nil) (h3.colB _ hx).2).1 hf
      · exact it_notFrag h hS8 (he ▸ hf)
      · have hle : x.1 + x.2 ≤ 2888 := (by decide : ∀ w ∈ D3.wr3, w.1 + w.2 ≤ 2888) x hx
        have hx0 : 0 < x.2 := by unfold InRange at hq; omega
        rw [Sym.inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
          toNat_add_ofNat _ _ (by omega)] at hq
        have := k4 x hx
        omega
    · show st.data.dmem.get? (g 56 + BitVec.ofNat 64 (0 + i)) = some (Sym.byteOf 1#64 i)
      rw [h56, Nat.zero_add]
      exact byte_of_word E.task rfl hi
    · show st.data.dmem.get? ((c1856.envAt cd g s.data).base 0 + BitVec.ofNat 64 (2200 + i)) =
        some (Sym.byteOf (BitVec.ofNat 64 18446744073709551615) i)
      rw [r0, ← add_ofNat_add, Fragment.fragBase_add m0 (by decide)]
      exact byte_of_word E.tag rfl hi

end

end

#guard_axioms start_at

end ProverAsm.Layout.X64.Build.S4
