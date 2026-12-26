module

public import ProverAsm.Layout.X64.Build.S4Free
public import ProverAsm.Layout.X64.Build.S2Walks
public import ProverAsm.Layout.X64.Build.D1End

/-!
# `split_stack` (S2): the stack's allocation

S2 starts at `c339`, where D1 joins. From there the runtime along the fragment is any `R` that meets `RunOk` (`RunD`
after D1's dispatch, `runD_ok`; D1 hands it over at `c339`, `P339`). The facts along S2 (`PA`) are `PR`'s with more
of the state `X` at the same runtime state.

- `QLen.committed`: `q`'s length is the model's `committed_len` (`qLenV_committed`: ghosts 42 and 43 are the
  `Layout`'s `mu` and `n_lanes`, `start_shape`, and `BuildPre`'s shape clause keeps the shift exact);
- `runA_walk`: a walk that writes the frame and `IN_TASK` keeps `R` and the blocks handed out;
- `rsD_off`: a byte of the dispatch's regions is none of the runtime's and off the callees' stack;
- `c339_step`: `w339` panics (`log_n_rows ≤ 5`), stops (`handle_error`), takes the dangling `q` (no slot) to `c574`,
  or calls `malloc` of `q`'s `8 · qLen` bytes, to `c534`;
- `c534_step`: a null block stops, else to `c574`, `q` a block handed out along the fragment (`QAt`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-! ## The facts -/

/-- **`g_powers`' buffer**: its `n` words (ghost 26) at ghost 22. -/
def gbOf (g : Nat → BitVec 64) : BitVec 64 × Nat := (g 22, 8 * (g 26).toNat)

/-- `gbOf` reads ghosts 22 and 26 alone. -/
theorem gbOf_congr {g g' : Nat → BitVec 64} (h22 : g' 22 = g 22) (h26 : g' 26 = g 26) : gbOf g' = gbOf g := by
  unfold gbOf
  rw [h22, h26]

/-- `gbOf` in ghosts that agree below `n`, `26 < n`. -/
theorem gbOf_lt {g g' : Nat → BitVec 64} {n : Nat} (he : ∀ j < n, g' j = g j) (hn : 26 < n) : gbOf g' = gbOf g :=
  gbOf_congr (he 22 (by omega)) (he 26 (by omega))

/-- An empty `g_powers`' buffer is apart from every block. -/
theorem gbOf_zero {g : Nat → BitVec 64} (h0 : g 26 = 0) (x : BitVec 64 × Nat) : BlockApart x (gbOf g) := by
  intro q _ hq
  unfold gbOf at hq
  rw [h0] at hq
  exact absurd hq (by simp [InRange])

/-- **A block's address 8-aligned** when it has 8 bytes or more, as the allocators hand them out. -/
abbrev Al8 (x : BitVec 64 × Nat) : Prop := 8 ≤ x.2 → x.1.toNat % 8 = 0

/-- `malloc`'s alignment gives `Al8`. -/
theorem al8_malloc {p : BitVec 64} {n : Nat} (h : MallocAligned n p) : Al8 (p, n) := fun h8 => h 3 (by decide) h8

/-- A nonempty block apart from `g_powers`' buffer is not it, unless the buffer is empty. -/
theorem gbOf_ne {g : Nat → BitVec 64} {x : BitVec 64 × Nat} (h : BlockApart x (gbOf g)) (hx : 0 < x.2) :
    g 26 = 0 ∨ x ≠ (g 22, 8 * (g 26).toNat) := by
  by_cases h0 : g 26 = 0
  · exact .inl h0
  · refine .inr fun he => ?_
    rw [he] at h hx
    exact h _ (inR _ hx) (inR _ hx)

section
variable [Host]

/-- **S2's facts**: `PR`'s, with `g_powers`' buffer's words (`GBuf`) and `X` of the ghosts at the runtime state `R`
holds at. -/
def PA (R : RtState → MachineData → Prop) (X : (Nat → BitVec 64) → RtState → MachineData → Prop) (σs : RtState)
    (T : Nat) (wp : BitVec 64) (k : Nat) (tb it : BitVec 64) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  PR (fun σ d => (R σ d ∧ GBuf g d) ∧ X g σ d) σs T 0 wp k tb it m0 g d

/-- **S2's facts at its start** (`c339`): `PR`'s with `g_powers`' buffer's words (`GBuf`). -/
def PG (R : RtState → MachineData → Prop) (σs : RtState) (T : Nat) (wp : BitVec 64) (k : Nat) (tb it : BitVec 64)
    (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PR (fun σ d => R σ d ∧ GBuf g d) σs T 0 wp k tb it m0 g d

variable {R R' : RtState → MachineData → Prop} {σs : RtState} {T : Nat} {pool wp : BitVec 64} {k : Nat}
  {tb it : BitVec 64} {m0 : MachineData} {g g' : Nat → BitVec 64} {d d' : MachineData}

/-- **`PR` across a step** that keeps the ghosts below `88` and data memory, from `R` to `R'` given `g_powers`'
buffer handed out (`FreshK`) when not empty. -/
theorem PR.stepK (hP : PR R σs T 0 wp k tb it m0 g d) (he : ∀ j < 88, g' j = g j)
    (hdf : d'.df = d.df) (hk : Kept d.dmem d'.dmem)
    (hr : ∀ σ, R σ d → (g 26 = 0 ∨ ProverAsm.Commit.X64.Keep.FreshK σs σ m0 (g 22, 8 * (g 26).toNat) d) → R' σ d') :
    PR R' σs T 0 wp k tb it m0 g' d' := by
  obtain ⟨⟨⟨-, σ, hrb, hbuf⟩, -⟩, -⟩ := id hP
  exact hP.move he hdf (hr σ hrb hbuf) (hbuf.imp id fun hf => hf.keep hf.1 hk)

end

/-! ## `g_powers`' buffer across S2's steps -/

section
variable [Host] {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches}
  {a : BuildArgs} {m0 : MachineData} {g : Nat → BitVec 64}

omit [Host] in
/-- `g_powers`' buffer's words in ghosts that keep 22 and 26. -/
theorem gbuf_congr {g' : Nat → BitVec 64} {d : MachineData} (hG : GBuf g d) (h22 : g' 22 = g 22)
    (h26 : g' 26 = g 26) : GBuf g' d := by
  unfold GBuf
  rw [h22, h26]
  exact hG

omit [Host] in
/-- **`g_powers`' buffer's words stay** where memory keeps its bytes. -/
theorem gbuf_agree {d d' : MachineData} (hG : GBuf g d)
    (hs : ∀ q, InRange (g 22) (8 * (g 26).toNat) q → d'.dmem.get? q = d.dmem.get? q) : GBuf g d' := fun j hj =>
  (hG j hj).of_agree fun i hi => hs _ (by rw [add_ofNat_add]; exact inR _ (by omega))

/-- **A byte of `g_powers`' buffer** (handed out, `FreshK`) is none of the frame's or `IN_TASK`'s. -/
theorem freshK_notFI (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {σ : RtState} {d : MachineData} {x : BitVec 64 × Nat} (hf : ProverAsm.Commit.X64.Keep.FreshK σs σ m0 x d)
    {q : BitVec 64} (hq : InRange x.1 x.2 q)
    (hw : Fragment.InFrag m0 2888 q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q) : False := by
  have hIt : (tb + addrOf inTaskDtpoffLabel, 1) ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] :=
    List.mem_append_right _ List.mem_cons_self
  rcases hw with hw | hw
  · exact FreshK_byte hf hq (h.frame.isSome h.rtPre.1 hS8 hw) (h.frame.byte hw).1
  · obtain ⟨l, hl, he⟩ := inRange_eq hw
    rw [he] at hq
    exact FreshK_byte hf hq (h.read_mapped hIt l hl) ((h.read hIt).2.1 l hl)

/-- **`g_powers`' buffer's words stay across a walk** whose writes are the frame's, `IN_TASK`'s or those of blocks
apart from the buffer. -/
theorem gbuf_walk (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {σ : RtState}
    {d d' : MachineData} {W : BitVec 64 → Prop} (hG : GBuf g d)
    (hbuf : g 26 = 0 ∨ ProverAsm.Commit.X64.Keep.FreshK σs σ m0 (g 22, 8 * (g 26).toNat) d)
    (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ q, W q → Fragment.InFrag m0 2888 q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∨
      ∃ b : BitVec 64 × Nat, BlockApart b (gbOf g) ∧ InRange b.1 b.2 q) : GBuf g d' := by
  refine gbuf_agree hG fun q hq => hs q fun hw => ?_
  rcases hbuf with h0 | hf
  · rw [h0] at hq
    exact absurd hq (by simp [InRange])
  rcases hW q hw with hw | hw | ⟨b, hb, hin⟩
  · exact freshK_notFI h hS8 hf hq (.inl hw)
  · exact freshK_notFI h hS8 hf hq (.inr hw)
  · exact hb q hin hq

/-- **`g_powers`' buffer's words stay across a call** from the frame's base, with `Sr + 8 ≤ S` bytes of stack, that
writes the frame and blocks apart from the buffer. -/
theorem gbuf_call (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {Sr : Nat}
    (hSr : Sr + 8 ≤ S) {σ σ' : RtState} {d d' : MachineData} {G : BitVec 64 → Prop} (hG0 : GBuf g d)
    (hbuf : g 26 = 0 ∨ ProverAsm.Commit.X64.Keep.FreshK σs σ m0 (g 22, 8 * (g 26).toNat) d)
    (hla : LiveApart σ d.dmem) (hrsp : rspOf d = Fragment.fragBase m0) (hpost : RtPost rt Sr σ σ' G d d')
    (hG : ∀ q, G q → Fragment.InFrag m0 2888 q ∨
      ∃ b : BitVec 64 × Nat, BlockApart b (gbOf g) ∧ InRange b.1 b.2 q) : GBuf g d' := by
  refine gbuf_agree hG0 fun q hq => hpost.2.2.2.1 q fun hw => ?_
  rcases hbuf with h0 | hf
  · rw [h0] at hq
    exact absurd hq (by simp [InRange])
  have hstk := h.rtPre.1
  rcases hw with ho | hs | hg | hn
  · obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    exact hla.1 _ hf.1 j hj ho
  · have hb := (Fragment.callee_scratch hstk hSr hrsp hs).1
    obtain ⟨i, hi, he⟩ := inRange_eq (inRange_mono hb (by omega) : scratchRet m0 S q)
    exact FreshK_byte hf hq (by rw [he]; exact hstk.2.2 i hi) fun ho =>
      h.rtPre.2.2.2.1 _ (inRange_mono hb (by omega)) ho
  · rcases hG q hg with hg | ⟨b, hb, hin⟩
    · exact FreshK_byte hf hq (h.frame.isSome hstk hS8 hg) (h.frame.byte hg).1
    · exact hb q hin hq
  · obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    have := hf.2.2.1 j hj
    rw [Option.isNone_iff_eq_none.mp hn] at this
    cases this

omit [Host] in
/-- **A new block `malloc` hands out** is none of the live blocks before it. -/
theorem handed_new {Sr : Nat} {σ σ' : RtState} {d d' : MachineData} (hla : LiveApart σ d.dmem)
    {b : BitVec 64 × Nat} (hH : Handed Sr σ σ' (fun _ => False) d d' b.1 b.2) (hpos : 0 < b.2) : b ∉ σ.live := by
  intro hb
  rcases (hH.2.2 0 hpos).1 with ho | hu | hf
  · exact hla.1 b hb 0 hpos ho
  · have := (hla.2.2 b hb).1 0 hpos
    rw [Option.isNone_iff_eq_none.mp hu] at this
    cases this
  · exact hf

omit [Host] in
/-- **A block a call hands out is apart from `g_powers`' buffer**: the buffer was live before the call, the block
was not, both are live after it. -/
theorem gb_apart_new {σ σ' : RtState} {d d' : MachineData} {x : BitVec 64 × Nat}
    (hbuf : g 26 = 0 ∨ ProverAsm.Commit.X64.Keep.FreshK σs σ m0 (g 22, 8 * (g 26).toNat) d)
    (hkl : ∀ y ∈ σ.live, y ∈ σ'.live) (hla : LiveApart σ' d'.dmem) (hx : x ∈ σ'.live) (hnx : x ∉ σ.live) :
    BlockApart x (gbOf g) := by
  rcases hbuf with h0 | hf
  · exact gbOf_zero h0 x
  · intro q h1 h2
    exact live_apart hla hx (hkl _ hf.1) (fun he => hnx (he ▸ hf.1)) h1 h2

end

/-- `q`'s length as `w339` computes it (`qLenS`): the `Layout`'s `n_lanes` (ghost 43) shifted by
`log_n_rows - 6` (ghost 42). -/
def qLenV (g : Nat → BitVec 64) : BitVec 64 :=
  BinOp.apply .shl .W64 (g 43) (BinOp.apply .merge .W8 (g 42) (BinOp.apply .add .W8 (BitVec.ofNat 64 58) (g 42)))

/-- `q`'s length (ghost 94): `qLenV`, below `2^61`, `log_n_rows` above `5`. -/
def QLen (g : Nat → BitVec 64) : Prop := g 94 = qLenV g ∧ (g 94).toNat < 2 ^ 61 ∧ 5 < (g 42).toNat

/-- `w339`'s shift count from `log_n_rows` (`58 + log_n_rows` in its low byte, masked by `63`): `log_n_rows - 6`. -/
theorem qShift_eq : ∀ mu < 70, 6 ≤ mu → shiftCount .W64 (BinOp.apply .merge .W8 (BitVec.ofNat 64 mu)
    (BinOp.apply .add .W8 (BitVec.ofNat 64 58) (BitVec.ofNat 64 mu))) = mu - 6 := by
  decide +kernel

/-- A 64-bit `shl`: the value shifted by the masked count. -/
theorem shl_W64 (x y : BitVec 64) : BinOp.apply .shl .W64 x y = x <<< shiftCount .W64 y := by
  simp only [BinOp.apply, low_W64, ext_W64]

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- **The `Layout`'s `mu` and `n_lanes`** (ghosts 42, 43), the start's words. -/
theorem start_shape (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {it : BitVec 64}
    {g : Nat → BitVec 64} {d : MachineData} (hB : PB k it m0 g d) :
    g 42 = BitVec.ofNat 64 a.layout.shape.mu ∧ g 43 = BitVec.ofNat 64 a.layout.shape.nLanes := by
  obtain ⟨-, -, -, -, hσ, -⟩ := hB
  have hb : (c0.envAt k (startG it m0) m0).base 0 = rspOf m0 - BitVec.ofNat 64 8 := by
    show ((c0.regions (startG it m0))[0]?.map (·.1)).getD 0 = _
    rw [c0_regions]
    rfl
  have ha : ∀ o, (c0.envAt k (startG it m0) m0).base 0 + BitVec.ofNat 64 (2440 + o) =
      off (proveBuildLoc.layout m0) o := fun o => by
    rw [hb, Fragment.fragBase_add m0 (by omega), show 2440 + o - 8 = 2432 + o by omega, BitVec.ofNat_add,
      ← BitVec.add_assoc]
    rfl
  have h96 := ha 96
  have h104 := ha 104
  simp only [Nat.reduceAdd] at h96 h104
  obtain ⟨-, -, -, -, -, -, -, -, hmu, hn, -⟩ := h.args
  refine ⟨?_, ?_⟩
  · rw [hσ 42 (by omega) (by omega), show sv σ0 42 = .load 0 2536 8 from rfl]
    refine (NativeRustcProverX64.Transcript.load_word (w := a.layout.shape.mu.toUInt64) ?_).trans rfl
    rw [h96]
    exact hmu.2
  · rw [hσ 43 (by omega) (by omega), show sv σ0 43 = .load 0 2544 8 from rfl]
    refine (NativeRustcProverX64.Transcript.load_word (w := a.layout.shape.nLanes.toUInt64) ?_).trans rfl
    rw [h104]
    exact hn.2

/-- **`q`'s length is `committed_len`**: `w339`'s `qLenV` over the start's `mu` and `n_lanes`, `log_n_rows`
above `5`. -/
theorem qLenV_committed (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {it : BitVec 64}
    {g : Nat → BitVec 64} {d : MachineData} (hB : PB k it m0 g d) (h5 : 5 < (g 42).toNat) :
    ProverAsm.Model.Witness.Columns.committedLen a.stackLayout.mu a.stackLayout.nLanes = some (qLenV g).toNat := by
  obtain ⟨h42, h43⟩ := start_shape h hB
  obtain ⟨hmu, hlen, -⟩ := h.shape
  have hm : (g 42).toNat = a.layout.shape.mu := by
    rw [h42, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hmu (by decide))
  have hn : a.layout.shape.nLanes < 2 ^ 64 :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) hlen
  show (if 6 ≤ a.layout.shape.mu then some (a.layout.shape.nLanes <<< (a.layout.shape.mu - 6)) else none) = _
  simp only [show 6 ≤ a.layout.shape.mu by omega, ↓reduceIte]
  unfold qLenV
  rw [shl_W64, h42, h43, qShift_eq _ hmu (by omega), BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlen]

/-- **`q`'s length (ghost 94) is `committed_len`** wherever S2 carries `QLen`. -/
theorem QLen.committed (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {it : BitVec 64}
    {g : Nat → BitVec 64} {d : MachineData} (hB : PB k it m0 g d) (hq : QLen g) :
    ProverAsm.Model.Witness.Columns.committedLen a.stackLayout.mu a.stackLayout.nLanes = some (g 94).toNat := by
  rw [hq.1]
  exact qLenV_committed h hB hq.2.2

end

section
variable [Kraken.Labels]

/-- **After `q`'s `malloc`** (`c534`): `q`'s length positive, the result (ghost 95) null or a block of its
`8 · qLen` bytes handed out along the fragment, none of `TABLES`' buffers, apart from `g_powers`' buffer. -/
def X534 (σs : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (g : Nat → BitVec 64) (σ : RtState)
    (d : MachineData) : Prop :=
  QLen g ∧ 0 < (g 94).toNat ∧
    (g 95 = 0 ∨ FreshB σs T sc [] σ m0 (g 95, 8 * (g 94).toNat) d ∧ (g 95, 8 * (g 94).toNat) ∉ gPowBlocks d.dmem ∧
      BlockApart (g 95, 8 * (g 94).toNat) (gbOf g) ∧ Al8 (g 95, 8 * (g 94).toNat))

/-- **`q` allocated** (`c574` on): no slot and the dangling `8`, or a block of `8 · qLen` bytes handed out along the
fragment, none of `TABLES`' buffers, apart from `g_powers`' buffer. -/
def QAt (σs : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (g : Nat → BitVec 64) (σ : RtState)
    (d : MachineData) : Prop :=
  QLen g ∧ ((g 94 = 0 ∧ g 95 = 8) ∨ (0 < (g 94).toNat ∧ FreshB σs T sc [] σ m0 (g 95, 8 * (g 94).toNat) d ∧
    (g 95, 8 * (g 94).toNat) ∉ gPowBlocks d.dmem ∧ BlockApart (g 95, 8 * (g 94).toNat) (gbOf g) ∧
    Al8 (g 95, 8 * (g 94).toNat)))

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {tk : List (BitVec 64 × Nat)} {R : RtState → MachineData → Prop} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
  {S' : SState}

/-- **A byte a walk of `limA` writes**: the frame's or `IN_TASK`'s. -/
theorem limA_byte (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hA : At2 k m0 8 Out H A P g st)
    (hrs0 : A.rs[0]? = some (17, 2888 + 8)) (hrs4 : A.rs[4]? = some (56, 1))
    (hg56 : g 56 = tb + addrOf inTaskDtpoffLabel) {q : BitVec 64} (hq : InLim (A.envAt k g st.data) limA q) :
    Fragment.InFrag m0 2888 q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q := by
  rcases inLim_append.mp hq with hq | hq
  · exact .inl (Fragment.inFrag_of_inLim (Fragment.region0 hA hrs0 _) h.frame.noWrap (by decide) hq)
  · have hb4 : (A.envAt k g st.data).regions[4]? = some (tb + addrOf inTaskDtpoffLabel, 1) := by
      show (A.regions g)[4]? = _
      rw [Cut.regions_get, hrs4, Option.map_some, hg56]
    exact .inr (inRange_of_inLim hb4 (hA.wf.noWrap 4 _ _ hb4) (Nat.le_refl _) hq)

/-- **`g_powers`' buffer's words stay across a walk of `limA`.** -/
theorem gbuf_walkA (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hA : At2 k m0 8 Out H A P g st) (hrs0 : A.rs[0]? = some (17, 2888 + 8)) (hrs4 : A.rs[4]? = some (56, 1))
    (hg56 : g 56 = tb + addrOf inTaskDtpoffLabel) {σ : RtState} (hG : GBuf g st.data)
    (hbuf : g 26 = 0 ∨ ProverAsm.Commit.X64.Keep.FreshK σs σ m0 (g 22, 8 * (g 26).toNat) st.data)
    (hm : Match (A.envAt k g st.data) S' st1.data) (hw : writesWithin S' limA = true) : GBuf g st1.data :=
  gbuf_walk h hS8 hG hbuf (hm.sameOutside_within hA.wf hw) fun _ hq =>
    (limA_byte h hA hrs0 hrs4 hg56 hq).imp_right .inl

/-- **A walk of S2** that writes the frame and `IN_TASK` (`limA`) keeps `R`, the blocks handed out and `TABLES`'
buffers. -/
theorem runA_walk (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 tk R) (hA : At2 k m0 8 Out H A P g st)
    (hrs0 : A.rs[0]? = some (17, 2888 + 8)) (hrs4 : A.rs[4]? = some (56, 1))
    (hg56 : g 56 = tb + addrOf inTaskDtpoffLabel) {σ : RtState} (hr : R σ st.data)
    (hm : Match (A.envAt k g st.data) S' st1.data) (hw : writesWithin S' limA = true) :
    R σ st1.data ∧ KeepsB σs T sc m0 σ σ st.data st1.data ∧ Kept st.data.dmem st1.data.dmem ∧
      gPowBlocks st1.data.dmem = gPowBlocks st.data.dmem := by
  have hk : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hs := hm.sameOutside_within hA.wf hw
  have hW := fun q (hq : InLim (A.envAt k g st.data) limA q) => limA_byte h hA hrs0 hrs4 hg56 hq
  obtain ⟨hr', hkb⟩ := hRO.walk hr hk hs fun q hq => (hW q hq).imp_right .inl
  exact ⟨hr', hkb, hk, gPow_walk (tk := []) (σ := σ) h hS8 (fun _ h => absurd h List.not_mem_nil) hs
    fun q hq => (hW q hq).imp_right .inl⟩

/-- **A byte of the dispatch's regions** (`rsD`) is none of the runtime's at a state `R` holds of, and off the
callees' stack. -/
theorem rsD_off (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 tk R) (hA : At2 k m0 8 Out H A P g st)
    {rest : List (Nat × Nat)} (hAr : A.rs = rsD ++ rest) (hAl : A.labels = labs1)
    (hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel)
    (h87 : g 87 = addrOf ".LCPI325_0") {σ : RtState} {d : MachineData} (hr : R σ d)
    {r : Nat} (hrD : r < rD) {b : BitVec 64} {n : Nat} (hrb : (A.envAt k g st.data).regions[r]? = some (b, n))
    {i : Nat} (hi : i < n) :
    ¬ σ.own (b + BitVec.ofNat 64 i) ∧ ¬ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) (b + BitVec.ofNat 64 i) := by
  have hrb' := hrb
  rw [show (A.envAt k g st.data).regions = A.regions g from rfl, Cut.regions_get, hAr] at hrb'
  have below : ∀ {q : BitVec 64}, ¬ scratchRet m0 S q → ¬ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) q :=
    fun hq hb => hq (inRange_mono hb (by omega))
  rcases (show r < 19 ∨ r = 19 ∨ r = 20 by unfold rD rLcpi0 rPool at hrD; have : rs1.length = 19 := rfl; omega) with
    hr19 | rfl | rfl
  · have hreg := s1_regionOf hA (rest := [(83, 0), (87, 16)] ++ rest)
      (by rw [hAr, rsD, rsN, List.append_assoc]) hAl hg hr19 hrb hi
    obtain ⟨-, hsome, hbel⟩ := b_off h hS8 hreg
    exact ⟨hRO.notOwn hr (.inl hreg) hsome, hbel⟩
  · rw [show (rsD ++ rest)[19]? = some (83, 0) from rfl, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hrb'
    obtain ⟨-, rfl⟩ := hrb'
    exact absurd hi (Nat.not_lt_zero i)
  · rw [show (rsD ++ rest)[20]? = some (87, 16) from rfl, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hrb'
    obtain ⟨rfl, rfl⟩ := hrb'
    rw [h87]
    obtain ⟨-, hmap, -, hby⟩ := lcpi0_ok (σ := σs) h hS8
    exact ⟨hRO.notOwn hr (.inr (.inr ⟨_, lcpi0_rod, inR _ hi⟩)) (hmap i hi), below (hby i hi).2⟩

end

/-- **Two ranges not apart share a byte**, the first nonempty, the second `Solid`. -/
theorem common_of_solid {b b2 : BitVec 64} {n n2 : Nat} (hn : 0 < n) (hn2 : Solid b2 n2) (h : ¬ Apart b n b2 n2) :
    ∃ a : BitVec 64, (b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + n) ∧
      (b2.toNat ≤ a.toNat ∧ a.toNat < b2.toNat + n2) := by
  rcases hn2 with hn2 | ⟨rfl, rfl⟩
  · exact common_of_not_apart hn hn2 h
  · exact absurd (apart_nil' b n) h

/-- The dispatch's regions: ghosts below `93`; each has bytes but the one of ghost 83, with none. -/
theorem rsD_ok : ∀ q ∈ rsD, q.1 < 93 ∧ (0 < q.2 ∨ q = (83, 0)) := by decide

/-- **A region of the dispatch's is `Solid`** at ghosts that place the one with no bytes at `0`. -/
theorem rsD_solid {r : Nat} {q : Nat × Nat} (hq : rsD[r]? = some q) {g : Nat → BitVec 64} (h83 : g 83 = 0) :
    Solid (g q.1) q.2 := by
  rcases (rsD_ok q (List.mem_of_getElem? hq)).2 with h | rfl
  · exact .inl h
  · exact .inr ⟨h83, rfl⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- **A block handed out along the fragment, born at a cut** as its last region `p`: data memory, not wrapping,
outer memory or unmapped at the start, and apart from the cut's other regions, each the dispatch's (a `StartByte`
each byte) or another live block. -/
theorem fresh2_freshB (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {B : Cut2}
    {g' : Nat → BitVec 64} {p : Nat} (hlen : B.rs.length = p + 1) (hborn : p ∈ B.born) {x : BitVec 64 × Nat}
    (hb : (B.regions g')[p]? = some x) {σ : RtState} {d : MachineData} (hf : FreshB σs T sc [] σ m0 x d)
    (hla : LiveApart σ d.dmem)
    (hreg : ∀ r2 b2 n2, r2 ≠ p → (B.regions g')[r2]? = some (b2, n2) →
      (Solid b2 n2 ∧ ∀ j < n2, StartByte σs T sc a m0 (b2 + BitVec.ofNat 64 j)) ∨ ((b2, n2) ∈ σ.live ∧ (b2, n2) ≠ x)) :
    Fresh2 m0 d (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) B g' p := by
  obtain ⟨⟨hl, -, hmap, hnw, hsrc⟩, hpos, -⟩ := hf
  refine fresh2_new hlen hborn hb hmap hnw (fun r2 b2 n2 hne hb2 _ => ?_) (fun i hi => ?_)
  · rcases hreg r2 b2 n2 hne hb2 with ⟨hn2, hs⟩ | ⟨hl2, hne2⟩
    · refine Classical.byContradiction fun hap => ?_
      obtain ⟨q, ⟨h1, h2⟩, h3, h4⟩ := common_of_solid hpos hn2 hap
      obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
      obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
      obtain ⟨ho, hsome, -, hline⟩ := hs j hj
      rw [← hj'] at ho hsome hline
      rcases hsrc i hi with hown | hu | ⟨y, hy, hin⟩
      · exact ho hown
      · unfold Unm at hu
        rw [Option.isNone_iff_eq_none.mp hu] at hsome
        cases hsome
      · rw [List.append_nil] at hy
        exact hline y hy hin
    · refine Classical.byContradiction fun hap => ?_
      have hn2 := (hla.2.2 _ hl2).2.2.2.2.1
      obtain ⟨q, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hpos hn2 hap
      obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
      obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
      exact live_apart hla hl hl2 (Ne.symm hne2) (inR _ hi) (by rw [hj']; exact inR _ hj)
  · rcases hsrc i hi with hown | hu | hin
    · exact .inl (outB_own h hS8 hown)
    · exact .inr (Option.isNone_iff_eq_none.mp hu)
    · rw [List.append_nil] at hin
      exact .inl (line_outB h (by rwa [List.append_nil]))

end

/-! ## `w339`'s conditions -/

section
variable [Kraken.Labels] {env : Env}

/-- **`log_n_rows` above `5`** past `panic_fmt`'s branch. -/
theorem mu_gt (h : ((SBool.cmp .ult .W64 (.var 42) (.lit 5)).or (SBool.cmp .eq .W64 (.var 42) (.lit 5))).eval env =
    false) : 5 < (env.vars 42).toNat := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Bool.or_eq_false_iff, BitVec.ult, decide_eq_false_iff_not,
    beq_eq_false_iff_ne, BitVec.toNat_ofNat] at h
  obtain ⟨h1, h2⟩ := h
  by_contra h3
  rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt h3) with h4 | h4
  · exact h1 (by simpa using h4)
  · exact h2 (BitVec.eq_of_toNat_eq (by simpa using h4))

/-- **A block not null** on `handle_error`'s other branch. -/
theorem ne_zero_of {j : Nat}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)).not.eval env = true) : env.vars j ≠ 0 := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, Bool.not_eq_true',
    beq_eq_false_iff_ne] at h
  exact h

end

/-! ## The steps -/

/-- The ghosts of `w339`'s edges, from 93 on. -/
theorem w339_ge : (∀ q ∈ σOfX [] c574 w339.S1, 93 ≤ q.1) ∧ ∀ q ∈ σOfX [95] c534 w339.S2, 93 ≤ q.1 :=
  ⟨fun q hq => of_decide_eq_true (List.all_eq_true.mp w339_ghosts.1 q hq),
    fun q hq => of_decide_eq_true (List.all_eq_true.mp w339_ghosts.2.1 q hq)⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {R : RtState → MachineData → Prop}

/-- **From `split_stack`'s start** (`c339`): `w339` stops, reaches `c574` with no slot, or calls `malloc` of `q`'s
bytes, its contract (with `Sr + 8 ≤ S` bytes of stack) returning at `c534`. -/
theorem c339_step
    (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) c339
      (PG R σs T wp k tb (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) c534
        (PA R (X534 σs T sc m0) σs T wp k tb (tb + addrOf inTaskDtpoffLabel) m0) g st2) ∨
      (∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) c574
        (PA R (QAt σs T sc m0) σs T wp k tb (tb + addrOf inTaskDtpoffLabel) m0) g st2) ∨ AtStop st2) st := by
  obtain ⟨⟨⟨hB, σ, ⟨hr, hG0⟩, hbuf⟩, h23⟩, -, h86, hT, h87⟩ := id hA.p
  have hg56 : g 56 = tb + addrOf inTaskDtpoffLabel := hB.2.2.2.1
  have hrs : c339.rs[0]? = some (17, 2896) := rfl
  have hstk := h.rtPre.1
  refine At2.walk (cuts := cutsS2) (jt := jt) hp hA w339 ⟨trivial, trivial, rfl, trivial, trivial⟩ ?_
  obtain ⟨r0, r3, -⟩ := stopsA_rsp
  obtain ⟨hge1, hge2⟩ := w339_ge
  obtain ⟨-, -, h94c, h94, h95⟩ := w339_ghosts
  refine ⟨fun s hl => (stop_leaf hp hA hrs hl.1 r0 (by decide) hl.2.2).mono fun _ h => .inr (.inr h),
    fun st1 hl => ?_, fun st1 hl => ?_,
    fun s hl => (stop_leaf hp hA hrs hl.1 r3 (by decide) hl.2.2).mono fun _ h => .inr (.inr h), trivial⟩
  · -- size `0`: the dangling `q`, to `c574`
    obtain ⟨hm, ⟨hz, hov, h5, -⟩, hpc⟩ := hl
    have hb := n_lt (x := qLenS) hov
    have hq0 := n_zero (x := qLenS) hz hb
    obtain ⟨hok, hcov⟩ := w339_q_ok
    have hw := writes_of_edgeOk2' hok
    have he : ∀ j < 93, gOf (σOfX [] c574 w339.S1) (c339.envAt k g st.data) j = g j :=
      fun j hj => gOf_low hge1 _ hj
    have e94 : gOf (σOfX [] c574 w339.S1) (c339.envAt k g st.data) 94 = qLenS.eval (c339.envAt k g st.data) := by
      show (sv _ 94).eval _ = _
      rw [sv, h94]
      rfl
    have e95 : gOf (σOfX [] c574 w339.S1) (c339.envAt k g st.data) 95 = 8 := by
      show (sv _ 95).eval _ = _
      rw [sv, h95]
      rfl
    have hk := hm.kept_ro hA.wf
    refine .done _ (.inr (.inl ⟨_, At2.next (B := c574) (p := rD) (lim := limA) (H' := fun _ _ => False)
      hA hm hpc hok (fresh2_none (by decide))
      (fun q hq => aliasD_at hA (rest := []) rfl rfl (B := c574) (rest' := []) rfl (fun j hj => he j (by omega))
        ((he 87 (by omega)).trans h87) _ q hq)
      (boundsD_at h hA (B := c574) rfl rfl rfl (he 17 (by omega)) ((he 87 (by omega)).trans h87) _)
      (fun q hq => .inl (hq.elim (fun hq => covered_all (fun _ _ => rfl) hcov hq) False.elim))
      (PR.stepK hA.p (fun j hj => he j (by omega)) hm.df hk fun σ' ⟨hr', hG'⟩ hbuf' =>
        ⟨⟨(runA_walk h hS8 hRO hA rfl rfl hg56 hr' hm hw).1,
          gbuf_congr (gbuf_walkA h hS8 hA rfl rfl hg56 hG' hbuf' hm hw) (he 22 (by omega)) (he 26 (by omega))⟩,
          ⟨?_, ?_, ?_⟩, .inl ⟨?_, e95⟩⟩)⟩))
    · rw [e94]
      unfold qLenV
      rw [he 42 (by omega), he 43 (by omega)]
      rfl
    · rw [e94]
      exact hb
    · rw [he 42 (by omega)]
      exact mu_gt h5
    · rw [e94]
      exact hq0
  · -- `malloc`'s call, to `c534`
    obtain ⟨hm, ⟨hz, hov, h5, -⟩, hpc⟩ := hl
    have hb := n_lt (x := qLenS) hov
    have hnp := n_pos (x := qLenS) hz hb
    obtain ⟨rdi, rsp⟩ := w339_malloc_regs
    obtain ⟨hok, hcov⟩ := w339_malloc_ok
    have hw := writes_of_callOk2 hok
    obtain ⟨hr1, -, hk, -⟩ := runA_walk h hS8 hRO hA rfl rfl hg56 hr hm hw
    have hG1 := gbuf_walkA h hS8 hA rfl rfl hg56 hG0 hbuf hm hw
    have hbuf1 : g 26 = 0 ∨ ProverAsm.Commit.X64.Keep.FreshK σs σ m0 (g 22, 8 * (g 26).toNat) st1.data :=
      hbuf.imp id fun hf => hf.keep hf.1 hk
    have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk
    have hrsp1 := ProverAsm.Commit.X64.Keep.rsp_frag hA hrs hm rsp
    have hrdi : (reg st1.data .rdi).toNat = 8 * (qLenS.eval (c339.envAt k g st.data)).toNat := by
      rw [show reg st1.data .rdi = _ from hm.regs _ _ rdi]
      exact size_eq hb
    have hpre := hRO.pre hr1 hk0 hrsp1 hSr
    refine (At2.call (B := c534) (σ := σOfX [95] c534 w339.S2) (res := [(.rax, 95)]) (resM := []) (p := rD)
      (lim := limA) (clim := []) (cp := [])
      (Rc := fun q => σ.own q ∨ scratch st1.data Sr q ∨ (st1.data.dmem.get? q).isNone) (H' := fun _ _ => False)
      (P' := PA R (X534 σs T sc m0) σs T wp k tb (tb + addrOf inTaskDtpoffLabel) m0)
      hA hm hpc (hmal σ) ⟨hpre, by rw [hrdi]; omega, hm.df.trans hB.1⟩ rfl hok fun st2 hq => ?_).mono
      fun _ h => .inl ⟨_, h⟩
    obtain ⟨⟨σ', hpost, hres⟩, hdf2⟩ := hq
    set g'' := gC (σOfX [95] c534 w339.S2) [(.rax, 95)] [] (c339.envAt k g st.data) st2.data with hg''
    have he : ∀ j < 93, g'' j = g j := fun j hj =>
      (gC_gok _ _ _ _ st2.data j (by simp [exOf]; omega)).trans (gOf_low hge2 _ hj)
    have e94 : g'' 94 = qLenS.eval (c339.envAt k g st.data) := by
      refine (gC_gok _ _ _ _ st2.data 94 (by simp [exOf])).trans ?_
      show (sv _ 94).eval _ = _
      rw [sv, h94c]
      rfl
    have e95 : g'' 95 = reg st2.data .rax := rfl
    have hkl : KeepsLive σ σ' := fun b hb => by
      rcases hres with ⟨-, hl⟩ | ⟨-, -, -, hl⟩ <;> rw [hl] <;> simp [hb]
    have hng : NoGift σ σ' st1.data := fun q hq =>
      (hpost.2.2.2.2.1 q hq).imp_right fun h => h.resolve_right id
    have hG : ∀ q, (fun _ => False) q → Fragment.InFrag m0 2888 q := fun _ h => h.elim
    have hstk := h.rtPre.1
    refine ⟨CallEff.of_rtpost_in hpost hk0
        (fun _ ha => (hRO.own hr1 ha).imp_right fun h => h.resolve_right fun ⟨_, hm, _⟩ => List.not_mem_nil hm)
        (fun _ ha => .inl (outB_below h hS8 (Fragment.callee_scratch hstk hSr hrsp1 ha).1)) (fun _ h => h.elim)
        (fun r b n hr i hi => hk _ (hA.wf.mapped r b n hr i hi)) (fun r b n hrb i hi hh => ?_),
      fun c hc => absurd hc List.not_mem_nil, fresh2_none (by decide),
      fun q hq => aliasD_at hA (rest := []) rfl rfl (B := c534) (rest' := []) rfl (fun j hj => he j (by omega))
        ((he 87 (by omega)).trans h87) _ q hq,
      boundsD_at h hA (B := c534) rfl rfl rfl (he 17 (by omega)) ((he 87 (by omega)).trans h87) _,
      fun q hq => .inl ?_, ?_⟩
    · have hrD : r < rD := by
        have := (List.getElem?_eq_some_iff.mp hrb).1
        exact this
      obtain ⟨ho, hbel⟩ := rsD_off h hS8 hRO hA (rest := []) rfl rfl ⟨hB.2.1, hB.2.2.1, hg56⟩ h87 hr1 hrD hrb hi
      exact hh.elim ho fun hs => hbel (Fragment.callee_scratch hstk hSr hrsp1 hs).1
    · rcases hq with hq | hq
      · exact covered_all (gC_gok _ _ _ _ st2.data) hcov (by rwa [List.append_nil] at hq)
      · exact hq.elim
    · obtain ⟨hR', -⟩ := hRO.call hSr hr1 hk0 hrsp1 hpost hng hkl (fun b hb hnb => by
        rcases hres with ⟨-, hl⟩ | ⟨-, hH, -, hl⟩
        · rw [hl] at hb
          exact absurd hb hnb
        · rw [hl] at hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact hH
          · exact absurd hb hnb) hG
      have hG2 : GBuf g st2.data := gbuf_call h hS8 hSr hG1 hbuf1 hpre.2.2.1 hrsp1 hpost fun _ h => h.elim
      refine PR.move hA.p (fun j hj => he j (by omega)) (hdf2.trans hB.1.symm)
        ⟨⟨hR', gbuf_congr hG2 (he 22 (by omega)) (he 26 (by omega))⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
        (hbuf.imp id fun hf => hf.keep (hkl _ hf.1) (hk.trans hpost.1.2))
      · rw [e94]
        unfold qLenV
        rw [he 42 (by omega), he 43 (by omega)]
        rfl
      · rw [e94]
        exact hb
      · rw [he 42 (by omega)]
        exact mu_gt h5
      · rw [e94]
        exact hnp
      · rcases hres with ⟨h0, -⟩ | ⟨-, hH, hal, hl⟩
        · exact .inl (e95.trans h0)
        · refine .inr ?_
          rw [e95, e94, ← hrdi]
          refine ⟨hRO.handed hSr hr1 hk0 hrsp1 hpost hH (by rw [hl]; exact List.mem_cons_self) (by omega) hG,
            handed_notGPow h hS8 hRO (fun _ h => absurd h List.not_mem_nil) hSr hr1 hk0 hrsp1 hpost (fun _ h => h.elim)
              hH (by omega), ?_, al8_malloc hal⟩
          rw [gbOf_lt he (by omega)]
          exact gb_apart_new hbuf1 hkl hpost.2.2.1 (by rw [hl]; exact List.mem_cons_self)
            (handed_new hpre.2.2.1 hH (by omega))

/-- **From `q`'s `malloc`'s return** (`c534`): a null block stops (`handle_error`), else `w534` reaches `c574`. -/
theorem c534_step (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) c534
      (PA R (X534 σs T sc m0) σs T wp k tb (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) c574
        (PA R (QAt σs T sc m0) σs T wp k tb (tb + addrOf inTaskDtpoffLabel) m0) g st2) ∨ AtStop st2) st := by
  obtain ⟨⟨⟨hB, -⟩, -⟩, -, -, -, h87⟩ := id hA.p
  have hg56 : g 56 = tb + addrOf inTaskDtpoffLabel := hB.2.2.2.1
  have hrs : c534.rs[0]? = some (17, 2896) := rfl
  refine At2.walk (cuts := cutsS2) (jt := jt) hp hA w534 ⟨trivial, trivial, trivial⟩ ?_
  obtain ⟨-, -, r1⟩ := stopsA_rsp
  refine ⟨fun st1 hl => ?_, fun s hl => (stop_leaf hp hA hrs hl.1 r1 (by decide) hl.2.2).mono fun _ h => .inr h,
    trivial⟩
  obtain ⟨hm, ⟨hc, -⟩, hpc⟩ := hl
  obtain ⟨hok, hcov⟩ := w534_ok
  have hw := writes_of_edgeOk2' hok
  have hk := hm.kept_ro hA.wf
  have hg : gOf [] (c534.envAt k g st.data) = g := rfl
  have h95 : g 95 ≠ 0 := ne_zero_of hc
  refine .done _ (.inl ⟨_, At2.next (B := c574) (σ := []) (p := rD) (lim := limA) (H' := fun _ _ => False)
    hA hm hpc hok (fresh2_none (by decide))
    (fun q hq => aliasD_at hA (rest := []) rfl rfl (B := c574) (rest' := []) rfl (fun _ _ => rfl) h87 _ q hq)
    (boundsD_at h hA (B := c574) rfl rfl rfl rfl h87 _)
    (fun q hq => .inl (hq.elim (fun hq => covered_all (fun _ _ => rfl) hcov hq) False.elim)) ?_⟩)
  rw [hg]
  refine PR.stepK hA.p (fun _ _ => rfl) hm.df hk fun σ ⟨⟨hr, hG⟩, hq, hpos, hx⟩ hbuf => ?_
  obtain ⟨hr', hkb, -, hgp⟩ := runA_walk h hS8 hRO hA rfl rfl hg56 hr hm hw
  refine ⟨⟨hr', gbuf_walkA h hS8 hA rfl rfl hg56 hG hbuf hm hw⟩, hq, .inr ⟨hpos, ?_⟩⟩
  rcases hx with h0 | ⟨hf, hng, hga, hal⟩
  · exact absurd h0 h95
  · exact ⟨hkb _ _ hf hf.1.1, by rw [hgp]; exact hng, hga, hal⟩

end

end

end ProverAsm.Layout.X64.Build
