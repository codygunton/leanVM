module

public import ProverAsm.Bus.X64.Balance.Steps.Scan
public import ProverAsm.Bus.X64.Balance.LayoutsPre
public import ProverAsm.Bus.X64.Balance.SamplesStep
public import ProverAsm.Transcript.X64Tier.Draw

/-!
# `prove_balance` from `β`'s draw to `push_terms`: the weights' and `β`'s values

`prove_balance` draws `w` (sixteen challenges) and `β` (the seventeenth), and `count_weights` builds the count
side's weights (`F192::ONE`, then zeros). From 871 on, side `s`'s weights are a block of 384 bytes in the frame's
`1888 + 64 s` array (ghost `1239 + 8 s`), its `β` the array's last three words (ghosts `1241 + 8 s` to
`1243 + 8 s`).

- `drawn`, `wtOf`, `betaOf`: the model's values, side `s`'s weight `i` and `β`;
- `BlkV`: the `LeafBlock`s built so far: their buffer, the model's blocks, the terms' blocks; `LV`: memory has them;
- `WV`: every side's weights in its block, its `β` in its ghosts, the layouts' offsets, the `LeafBlock`s so far;
  `WQ a V Q`: a cut's facts `Q` with `WV`;
- `WL`: the blocks of memory that `WV` reads are blocks of `L`; `WV.keepL`: `WV` where memory agrees on `L`'s bytes;
- `leaf_keepZ`: a leaf whose writes miss the bytes `Z`, in blocks of `L`, but in the frame keeps them;
  `leaf_keep7`: a leaf that writes the frame and region 7 keeps a range apart from region 7.
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open LeanVM.Parameters
open ProverAsm.Transcript.X64Tier (LimbsAt)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

@[expose] public section

/-! ## The values -/

/-- **Draw `i` of `prove_balance`'s seventeen**: `w[i]` below 16, `β` at 16. -/
def drawn (a : BalanceArgs) (i : Nat) : E := (sampledN a.ps.sponge 17).1.getD i 0

/-- **Side `s`'s weight `i`**: the drawn `w[i]` on the push and pull sides, `count_weights`' on the count side. -/
def wtOf (a : BalanceArgs) (s i : Nat) : E :=
  if s = 2 then ProverAsm.Model.Bus.Balance.countWeights.getD i 0 else drawn a i

/-- **Side `s`'s `β`**: the drawn `β` on the push and pull sides, `0` on the count side. -/
def betaOf (a : BalanceArgs) (s : Nat) : E := if s = 2 then 0 else drawn a 16

/-- **Side `s`'s sixteen weights** in the 384 bytes from `p`. -/
def WtsAt (a : BalanceArgs) (s : Nat) (d : DataMem) (p : BitVec 64) : Prop :=
  ∀ i < 16, BytesAt d (off p (24 * i)) (wtOf a s i).toBytes

/-- **The `LeafBlock`s built so far**: the address of the first (the blocks' `Vec`'s buffer), the model's blocks, and
the terms' blocks of memory. -/
structure BlkV where
  p : BitVec 64
  lbs : List ProverAsm.Model.Bus.Leaves.LeafBlock
  X : List (BitVec 64 × Nat)

/-- No `LeafBlock` yet: an empty `Vec`'s dangling buffer. -/
def BlkV.nil : BlkV := ⟨BitVec.ofNat 64 8, [], []⟩

/-- **A `LeafBlock` at `p`**, its terms in a block of `X`. -/
def LBAt (X : List (BitVec 64 × Nat)) (d : DataMem) (p : BitVec 64) (lb : ProverAsm.Model.Bus.Leaves.LeafBlock) :
    Prop :=
  ∃ tp, ProverAsm.Contract.Bus.Callees.LeafBlockAt d p tp lb ∧
    (0 < lb.terms.size → InL X tp (48 * lb.terms.size)) ∧ NoWrap tp (48 * lb.terms.size)

/-- **Memory has the `LeafBlock`s so far**, 88 bytes each. -/
def LV (V : BlkV) (d : DataMem) : Prop :=
  ∀ j (h : j < V.lbs.length), LBAt V.X d (off V.p (88 * j)) V.lbs[j]

/-- **The layouts' offsets**: layout `l`'s, the model's, at ghost `c + 4 l`. -/
def OV (a : BalanceArgs) (c : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  ∀ l < 3, ProverAsm.Statement.Whir.UsizesAt d (g (c + 4 * l))
    (ProverAsm.Model.Bus.Balance.layout (sideBs a l)).offsets

/-- **The values the blocks' loops read**: side `s`'s weights in its block (ghost `1239 + 8 s`), its `β` in ghosts
`1241 + 8 s` to `1243 + 8 s`; the layouts' offsets (ghosts `1163 + 4 l`); the `LeafBlock`s so far (`V`). -/
def WV (a : BalanceArgs) (V : BlkV) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  (∀ s < 3, WtsAt a s d (g (1239 + 8 * s)) ∧ LimbsAt (betaOf a s) g (1241 + 8 * s)) ∧ OV a 1163 g d ∧ LV V d

/-- **The memory `WV` reads lies in blocks of `L`.** -/
def WL (a : BalanceArgs) (V : BlkV) (L : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) : Prop :=
  (∀ s < 3, (g (1239 + 8 * s), 384) ∈ L) ∧
    (∀ l < 3, sideBs a l ≠ [] → (g (1163 + 4 * l), 8 * (sideBs a l).length) ∈ L) ∧
    (V.lbs = [] ∨ InL L V.p (88 * V.lbs.length)) ∧ ∀ x ∈ V.X, x ∈ L

/-- **A cut's facts `Q` with the values the blocks' loops read** (`WV`). -/
def WQ (a : BalanceArgs) (V : BlkV)
    (Q : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop :=
  fun σ L g d => Q σ L g d ∧ WV a V g d.dmem

/-- **A cut's facts `Q` in side `s`'s blocks**: `WQ`, and the side's `β` copied to `1136(%rsp)` (ghosts 1142 to
1144). -/
def WQB (a : BalanceArgs) (V : BlkV) (s : Nat)
    (Q : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop :=
  fun σ L g d => WQ a V Q σ L g d ∧ LimbsAt (betaOf a s) g 1142

/-- The ghosts `WV` reads: each side's weights' block, its `β`, its layout's offsets. -/
def wvG : List Nat :=
  (List.range 3).flatMap fun s => [1239 + 8 * s, 1241 + 8 * s, 1242 + 8 * s, 1243 + 8 * s, 1163 + 4 * s]

/-! ## Limbs and bytes -/

/-- A challenge's limbs in other ghosts that agree with them. -/
theorem LimbsAt.move {x : E} {g g' : Nat → BitVec 64} {v v' : Nat} (h : LimbsAt x g v)
    (he : ∀ k < 3, g' (v' + k) = g (v + k)) : LimbsAt x g' v' := fun k hk t ht => by
  rw [he k hk]; exact h k hk t ht

/-- **An element's bytes from its limbs' words**: memory holds the bytes of the ghosts `v` to `v + 2`. -/
theorem bytesAt_of_limbsAt {x : E} {g : Nat → BitVec 64} {v : Nat} (hx : LimbsAt x g v) {d : DataMem}
    {p : BitVec 64} (hm : ∀ k < 3, ∀ t < 8, d.get? (p + BitVec.ofNat 64 (8 * k + t)) = some (byteOf (g (v + k)) t)) :
    BytesAt d p x.toBytes := fun i hi => by
  have hl : x.toBytes.length = 24 := LayoutTables.E_toBytes_length x
  have hi' : i = 8 * (i / 8) + i % 8 := (Nat.div_add_mod i 8).symm
  have e := hm (i / 8) (by omega) (i % 8) (by omega)
  rw [← hi', hx (i / 8) (by omega) (i % 8) (by omega), ← hi', List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some] at e
  exact e

/-- **An element's limbs from its bytes**: ghosts `v` to `v + 2` the words of `x`'s bytes at `p`. -/
theorem limbsAt_of_bytesAt {x : E} {d : DataMem} {p : BitVec 64} (hb : BytesAt d p x.toBytes)
    {g : Nat → BitVec 64} {v : Nat} (hg : ∀ k < 3, g (v + k) = word d (p + BitVec.ofNat 64 (8 * k))) :
    LimbsAt x g v :=
  ProverAsm.Transcript.X64Tier.limbsAt_of (fun i hi => by
    have hl : x.toBytes.length = 24 := LayoutTables.E_toBytes_length x
    rw [hb i (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]) hg

/-- **`0`'s limbs**: three zero words. -/
theorem limbsAt_zero {g : Nat → BitVec 64} {v : Nat} (h : ∀ k < 3, g (v + k) = 0) : LimbsAt 0 g v :=
  fun k hk t ht => by
    rw [h k hk]
    revert t
    revert k
    decide +kernel

/-- **`count_weights`' limbs**: weight `i` the words `3 i` to `3 i + 2` of `1, 0, 0, …`. -/
theorem limbsAt_count : ∀ i < 16, LimbsAt (ProverAsm.Model.Bus.Balance.countWeights.getD i 0)
    (fun q => BitVec.ofNat 64 (if q = 0 then 1 else 0)) (3 * i) := by
  unfold LimbsAt
  decide +kernel

/-- The push and the pull sides' weights are the same. -/
theorem WtsAt.side {a : BalanceArgs} {s s' : Nat} {d : DataMem} {p : BitVec 64} (h : WtsAt a s d p) (hs : s ≠ 2)
    (hs' : s' ≠ 2) : WtsAt a s' d p := fun i hi => by
  have := h i hi
  simp only [wtOf, ite_eq_right hs] at this
  simp only [wtOf, ite_eq_right hs']
  exact this

/-- Bytes in memory that agrees on them. -/
theorem BytesAt.of_eq {d d' : DataMem} {p : BitVec 64} {bs : List UInt8} (h : BytesAt d p bs)
    (he : ∀ i < bs.length, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) : BytesAt d' p bs :=
  fun i hi => by rw [he i hi]; exact h i hi

/-- Side `s`'s weights where memory agrees on their 384 bytes. -/
theorem WtsAt.keep {a : BalanceArgs} {s : Nat} {d d' : DataMem} {p : BitVec 64} (h : WtsAt a s d p)
    (he : ∀ i < 384, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) : WtsAt a s d' p :=
  fun i hi => BytesAt.of_eq (h i hi) fun j hj => by
    rw [LayoutTables.E_toBytes_length] at hj
    simp only [off]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact he _ (by omega)

/-- A range within a block does not wrap. -/
theorem InL.nowrap {L : List (BitVec 64 × Nat)} {b : BitVec 64} {n : Nat} (h : InL L b n)
    (hnw : ∀ x ∈ L, NoWrap x.1 x.2) : NoWrap b n := by
  obtain ⟨x, hx, h1, h2⟩ := h
  have := hnw x hx
  unfold NoWrap at this ⊢
  omega

theorem InL.mono {L L' : List (BitVec 64 × Nat)} {b : BitVec 64} {n : Nat} (h : InL L b n)
    (hL : ∀ x ∈ L, x ∈ L') : InL L' b n :=
  let ⟨x, hx, h1, h2⟩ := h
  ⟨x, hL x hx, h1, h2⟩

theorem InL.head {L : List (BitVec 64 × Nat)} {b : BitVec 64} {n m : Nat} (h : InL L b n) (hm : m ≤ n) :
    InL L b m :=
  let ⟨x, hx, h1, h2⟩ := h
  ⟨x, hx, h1, by omega⟩

/-- **A `LeafBlock` where memory agrees** on its 88 bytes and the terms' blocks. -/
theorem LBAt.keep {X : List (BitVec 64 × Nat)} {d d' : DataMem} {p : BitVec 64}
    {lb : ProverAsm.Model.Bus.Leaves.LeafBlock} (h : LBAt X d p lb) (hp : Agree d d' p 88)
    (hk : ∀ q, InBlk X q → d'.get? q = d.get? q) : LBAt X d' p lb := by
  obtain ⟨tp, hlb, hin, hnw⟩ := h
  refine ⟨tp, lb_agree hlb hp ?_, hin, hnw⟩
  rcases Nat.eq_zero_or_pos lb.terms.size with h0 | h0
  · intro _ ho
    rw [h0] at ho
    omega
  · exact (hin h0).agree hnw hk

/-- **The `LeafBlock`s so far where memory agrees on the bytes of blocks of `L`** that hold them. -/
theorem LV.keepL {V : BlkV} {L : List (BitVec 64 × Nat)} {d d' : DataMem} (h : LV V d)
    (hnw : ∀ x ∈ L, NoWrap x.1 x.2) (hp : V.lbs = [] ∨ InL L V.p (88 * V.lbs.length)) (hX : ∀ x ∈ V.X, x ∈ L)
    (hk : ∀ q, InBlk L q → d'.get? q = d.get? q) : LV V d' := fun j hj => by
  have hp' := hp.resolve_left fun h0 => by rw [h0] at hj; exact absurd hj (Nat.not_lt_zero _)
  exact (h j hj).keep ((hp'.agree (hp'.nowrap hnw) hk).sub (by omega)) fun q hq => hk q (inBlk_sub hX hq)

/-- The `LeafBlock`s so far, their terms in more blocks. -/
theorem LV.mono {p : BitVec 64} {lbs : List ProverAsm.Model.Bus.Leaves.LeafBlock} {X X' : List (BitVec 64 × Nat)}
    {d : DataMem} (h : LV ⟨p, lbs, X⟩ d) (hX : ∀ x ∈ X, x ∈ X') : LV ⟨p, lbs, X'⟩ d := fun j hj =>
  let ⟨tp, h1, h2, h3⟩ := h j hj
  ⟨tp, h1, fun h0 => (h2 h0).mono hX, h3⟩

/-- **The layouts' offsets where memory agrees on the bytes of blocks of `L`**, theirs among them. -/
theorem OV.keepL {a : BalanceArgs} {c c' : Nat} {g g' : Nat → BitVec 64} {L : List (BitVec 64 × Nat)}
    {d d' : DataMem} (h : OV a c g d) (hnw : ∀ x ∈ L, NoWrap x.1 x.2)
    (hL : ∀ l < 3, sideBs a l ≠ [] → (g (c + 4 * l), 8 * (sideBs a l).length) ∈ L)
    (hg : ∀ l < 3, g' (c' + 4 * l) = g (c + 4 * l)) (hk : ∀ q, InBlk L q → d'.get? q = d.get? q) :
    OV a c' g' d' := fun l hl => by
  rw [hg l hl]
  refine usizesAt_of_eq (h l hl) fun i hi => ?_
  rw [offsets_len] at hi
  have hx := hL l hl fun h0 => by rw [h0] at hi; exact absurd hi (Nat.not_lt_zero _)
  exact hk _ (inBlk_of hx (hnw _ hx) hi)

theorem WL.mono {a : BalanceArgs} {V : BlkV} {L L' : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    (h : WL a V L g) (hL : ∀ x ∈ L, x ∈ L') : WL a V L' g :=
  ⟨fun s hs => hL _ (h.1 s hs), fun l hl h0 => hL _ (h.2.1 l hl h0), h.2.2.1.imp_right fun h => h.mono hL,
    fun x hx => hL _ (h.2.2.2 x hx)⟩

theorem wvG_mem {s j : Nat} (hs : s < 3)
    (hj : j ∈ [1239 + 8 * s, 1241 + 8 * s, 1242 + 8 * s, 1243 + 8 * s, 1163 + 4 * s]) : j ∈ wvG :=
  List.mem_flatMap.mpr ⟨s, List.mem_range.mpr hs, hj⟩

theorem WL.congr {a : BalanceArgs} {V : BlkV} {L : List (BitVec 64 × Nat)} {g g' : Nat → BitVec 64}
    (h : WL a V L g) (hg : ∀ j ∈ wvG, g' j = g j) : WL a V L g' :=
  ⟨fun s hs => by rw [hg _ (wvG_mem hs (by simp))]; exact h.1 s hs,
    fun l hl h0 => by rw [hg _ (wvG_mem hl (by simp))]; exact h.2.1 l hl h0, h.2.2⟩

/-! ## What a leaf keeps -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

/-- **A leaf keeps the bytes `Z`** of blocks of `L` that its writes miss but in the frame: a frame byte is on the
entry's stack, no block's. -/
theorem leaf_keepZ (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k m0 fsz (Quiet σ0 S a m0) H A P g st (rtRel σ0.own))
    {E : List Nat} {σ : RtState} {d : MachineData} {L : List (BitVec 64 × Nat)} (hreg : RegOk σ0 S m0 A E g L)
    (hB : Blocks σ0 m0 σ d L) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) (hl : LimOk A E lim = true)
    {Z : BitVec 64 → Prop} (hZ : ∀ p, Z p → InBlk L p)
    (hnz : ∀ q ∈ lim, q.1 = 0 ∨ ∀ p, Z p → ¬InLim (A.envAt k g st.data) [q] p) :
    ∀ p, Z p → st'.data.dmem.get? p = st.data.dmem.get? p := fun p hp =>
  hm.sameOutside_within hA.wf hw p fun ⟨q, hq, hrest⟩ => by
    have hin : InLim (A.envAt k g st.data) [q] p := ⟨q, List.mem_singleton_self _, hrest⟩
    rcases hnz q hq with h0 | hn
    · obtain ⟨b, sz, hb', h1, h2⟩ := hrest
      have hb'' : (A.regions g)[0]? = some (b, sz) := by rw [← h0]; exact hb'
      rcases hreg 0 b sz hb'' with ⟨-, rfl, rfl⟩ | ⟨h00, -⟩ | ⟨h00, -⟩
      · have hfz : fsz = 2464 := rfl
        have hle : q.2.2 ≤ 2416 := by
          have := List.all_eq_true.mp hl q hq
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
          rcases this.1 with ⟨-, hle⟩ | ⟨hne, -⟩
          · exact hle
          · exact absurd h0 (by simpa using hne)
        obtain ⟨hS0, hS1⟩ := stack_facts h.toBalanceEntry
        have hlo := toNat_sub_ofNat (x := rspOf m0) hS0
        have hsr : scratchRet m0 S p := by
          rw [toNat_sub_ofNat (by omega)] at h1 h2
          unfold scratchRet
          rw [inRange_iff (by rw [hlo]; omega), hlo]
          omega
        exact not_src (stack_entry h hsr).1 (stack_entry h hsr).2 (blk_byte hB (hZ p hp)).1
      · exact absurd rfl h00
      · exact absurd rfl h00
    · exact hn p hp hin

/-- **A frame-only leaf keeps the bytes of blocks of `L`.** -/
theorem leaf_keepB (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k m0 fsz (Quiet σ0 S a m0) H A P g st (rtRel σ0.own))
    {E : List Nat} {σ : RtState} {d : MachineData} {L : List (BitVec 64 × Nat)} (hreg : RegOk σ0 S m0 A E g L)
    (hB : Blocks σ0 m0 σ d L) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hw : writesWithin Sy (limOf Sy) = true) (hl : LimOk A E (limOf Sy) = true)
    (hfo : (limOf Sy).all (·.1 == 0) = true) :
    ∀ p, InBlk L p → st'.data.dmem.get? p = st.data.dmem.get? p :=
  leaf_keepZ h hS hA hreg hB hm hw hl (fun _ hp => hp) fun q hq =>
    .inl (by simpa using List.all_eq_true.mp hfo q hq)

/-- **A leaf that writes the frame and region 7 keeps a range within a block of `L`** apart from region 7. -/
theorem leaf_keep7 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k m0 fsz (Quiet σ0 S a m0) H A P g st (rtRel σ0.own))
    {E : List Nat} {σ : RtState} {d : MachineData} {L : List (BitVec 64 × Nat)} (hreg : RegOk σ0 S m0 A E g L)
    (hB : Blocks σ0 m0 σ d L) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) (hl : LimOk A E lim = true)
    {b7 : BitVec 64} {n7 : Nat} (h7 : (A.regions g)[7]? = some (b7, n7)) (hs7 : sizeAt A.toCut 7 = n7)
    (hnw7 : NoWrap b7 n7) (hon : lim.all (fun q => q.1 == 0 || q.1 == 7) = true) {b : BitVec 64} {n : Nat}
    (hin : InL L b n) (hap : Apart b7 n7 b n) : Agree st.data.dmem st'.data.dmem b n := by
  have hnw : NoWrap b n := hin.nowrap fun x hx => (hB.2 x hx).2.1.2.1
  refine fun i hi => leaf_keepZ h hS hA hreg hB hm hw hl (Z := InRange b n)
    (fun p hp => ?_) (fun q hq => ?_) _ (ProverAsm.Transcript.X64Tier.inRange_add _ hi)
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hp
    exact hin.byte hnw hi
  · have hq7 := List.all_eq_true.mp hon q hq
    simp only [Bool.or_eq_true, beq_iff_eq] at hq7
    refine hq7.imp_right fun hr7 p hp ⟨q', hq', b', sz, hb, h1, h2⟩ => ?_
    rw [List.mem_singleton] at hq'
    subst q'
    have hsz := List.all_eq_true.mp hl q hq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsz
    have hb' : (A.regions g)[7]? = some (b', sz) := by rw [← hr7]; exact hb
    rw [h7, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [hr7, hs7] at hsz
    have := hsz.2
    exact ProverAsm.Bus.X64.Balance.not_inRange_of_apart (apart_flip hap) hnw hnw7
      (by rw [inRange_iff hnw7]; omega) hp

end

/-- Side `s`'s weights where memory agrees on the bytes of blocks of `L`, their block among them. -/
theorem WtsAt.keepL {a : BalanceArgs} {s : Nat} {σ0 : RtState} {m0 : MachineData} {σ : RtState} {d0 : MachineData}
    {L : List (BitVec 64 × Nat)} (hB : Blocks σ0 m0 σ d0 L) {d d' : DataMem} {p : BitVec 64} (h : WtsAt a s d p)
    (hx : (p, 384) ∈ L) (hk : ∀ q, InBlk L q → d'.get? q = d.get? q) : WtsAt a s d' p :=
  h.keep fun _ hi => hk _ (inBlk_of hx (hB.2 _ hx).2.1.2.1 hi)

/-- **`WV` where memory agrees on the bytes of blocks of `L`** that hold what it reads (`WL`). -/
theorem WV.keepL {a : BalanceArgs} {V : BlkV} {σ0 : RtState} {m0 : MachineData} {σ : RtState} {d0 : MachineData}
    {L : List (BitVec 64 × Nat)} (hB : Blocks σ0 m0 σ d0 L) {g g' : Nat → BitVec 64} {d d' : DataMem}
    (h : WV a V g d) (hW : WL a V L g) (hg : ∀ j ∈ wvG, g' j = g j)
    (hk : ∀ q, InBlk L q → d'.get? q = d.get? q) : WV a V g' d' := by
  have hnw : ∀ x ∈ L, NoWrap x.1 x.2 := fun x hx => (hB.2 x hx).2.1.2.1
  refine ⟨fun s hs => ?_, h.2.1.keepL hnw hW.2.1 (fun l hl => hg _ (wvG_mem hl (by simp))) hk,
    h.2.2.keepL hnw hW.2.2.1 hW.2.2.2 hk⟩
  obtain ⟨hw, hb⟩ := h.1 s hs
  refine ⟨?_, LimbsAt.move hb fun k hk => hg _ (wvG_mem hs (by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] <;> omega))⟩
  rw [hg _ (wvG_mem hs List.mem_cons_self)]
  exact hw.keepL hB (hW.1 s hs) hk

/-- A block's byte is not in a range within the newest block. -/
theorem tail_not_range {σ0 : RtState} {m0 : MachineData} {σ : RtState} {d : MachineData} {b : BitVec 64} {n : Nat}
    {L : List (BitVec 64 × Nat)} (hB : Blocks σ0 m0 σ d ((b, n) :: L)) {q : BitVec 64} (hq : InBlk L q)
    {b' : BitVec 64} {n' : Nat} (h1 : b.toNat ≤ b'.toNat) (h2 : b'.toNat + n' ≤ b.toNat + n) : ¬InRange b' n' q := by
  intro hr
  obtain ⟨x, hx, h3, h4⟩ := hq
  have hap := (List.pairwise_cons.mp hB.1).1 x hx
  have hnw := (hB.2 _ List.mem_cons_self).2.1.2.1
  unfold NoWrap at hnw
  unfold Apart at hap
  dsimp only at hnw hap
  rw [inRange_iff (by omega)] at hr
  omega

/-- The blocks but the newest. -/
theorem Blocks.tail {σ0 : RtState} {m0 : MachineData} {σ : RtState} {d : MachineData} {x : BitVec 64 × Nat}
    {L : List (BitVec 64 × Nat)} (hB : Blocks σ0 m0 σ d (x :: L)) : Blocks σ0 m0 σ d L :=
  ⟨(List.pairwise_cons.mp hB.1).2, fun y hy => hB.2 y (List.mem_cons_of_mem _ hy)⟩

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData} {k : Nat} {V : BlkV}

/-- **`WV` across an edge leaf that writes only the frame**, its ghosts `wvG` kept. -/
theorem WV.edge (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g g' : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k m0 fsz (Quiet σ0 S a m0) H A P g st (rtRel σ0.own))
    {XA : List Nat} {σ : RtState} {d : MachineData} {L : List (BitVec 64 × Nat)}
    (hreg : RegOk σ0 S m0 A (entryB ++ XA) g L) (hB : Blocks σ0 m0 σ d L) {lf : Leaf} {p : Nat}
    {σo : Option (List (Nat × Sym))} {wo : Option (List Write)} (hok : leafOk A (.edge B p σo wo) lf = true)
    (hlimA : (limOf lf.S).all (fun q => !XA.contains q.1) = true) (hl : lf.Holds (A.envAt k g st.data) k st')
    (hfo : (limOf lf.S).all (·.1 == 0) = true) (hW : WL a V L g) (hkw : ∀ j ∈ wvG, g' j = g j)
    (hv : WV a V g st.data.dmem) : WV a V g' st'.data.dmem :=
  hv.keepL hB hW hkw (leaf_keepB h hS hA hreg hB hl.1 (leafOk_edge_within hok)
    (limOkE_of (leafOk_edge_low hok).1 hlimA) hfo)

/-- **`WQ` across an edge whose leaf writes only the frame**: an edge `F` from `A` (facts `Q`) to `B` (facts `Q'`), the
ghosts `wvG` kept, from a cut whose blocks hold what `WV` reads, carries `WV`. -/
theorem At2.wqF (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {A B : Cut2} {XA XB : List Nat}
    {Q Q' : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64}
    {st st' : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A (BaseE rt S σ0 m0 a XA A (WQ a V Q)) g st (rtRel σ0.own))
    (F : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A (BaseE rt S σ0 m0 a XA A Q) g st (rtRel σ0.own) →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) B (BaseE rt S σ0 m0 a XB B Q') g' st' (rtRel σ0.own))
    (hQW : ∀ σ L g d, Q σ L g d → WL a V L g)
    {lf : Leaf} {p : Nat} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk A (.edge B p σo wo) lf = true) (hlimA : (limOf lf.S).all (fun q => !XA.contains q.1) = true)
    (hl : lf.Holds (A.envAt k g st.data) k st') (hfo : (limOf lf.S).all (·.1 == 0) = true)
    (hkw : ∀ j ∈ wvG, g' j = g j) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) B (BaseE rt S σ0 m0 a XB B (WQ a V Q')) g' st' (rtRel σ0.own) := by
  obtain ⟨hdf, hargs, σ, L, hs, hreg, hq, hwv⟩ := hA.p
  have hB := F { hA with p := ⟨hdf, hargs, σ, L, hs, hreg, hq⟩ }
  obtain ⟨d1, d2, σ', L', s1, s2, s3⟩ := hB.p
  exact { hB with p := ⟨d1, d2, σ', L', s1, s2, s3,
    WV.edge h hS hA hreg hs.2.2.1 hok hlimA hl hfo (hQW σ L g st.data hq) hkw hwv⟩ }

/-- **`WV` across a call leaf** that writes only the frame, then a call that keeps the bytes of the blocks `L`
that hold what it reads, the ghosts `wvG` kept. -/
theorem WV.call (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g g' : Nat → BitVec 64} {st st1 : MachineState} {d2 : DataMem}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) H A P g st (rtRel σ0.own)) {XA : List Nat} {σ : RtState} {d : MachineData}
    {L : List (BitVec 64 × Nat)} (hreg : RegOk σ0 S m0 A (entryB ++ XA) g L) (hB : Blocks σ0 m0 σ d L) {lf : Leaf}
    {c : CallB} (hok : leafOk A (.callTo c) lf = true)
    (hlimA : (limOf lf.S).all (fun q => !XA.contains q.1) = true) (hl : lf.Holds (A.envAt k g st.data) k st1)
    (hfo : (limOf lf.S).all (·.1 == 0) = true) (hW : WL a V L g)
    (hkw : ∀ j ∈ wvG, g' j = g j) (hkeep : ∀ q, InBlk L q → d2.get? q = st1.data.dmem.get? q)
    (hv : WV a V g st.data.dmem) : WV a V g' d2 :=
  (hv.keepL hB hW hkw (leaf_keepB h hS hA hreg hB hl.1 (leafOk_call_within hok)
    (limOkE_of (leafOk_call_low hok).1 hlimA) hfo)).keepL hB (hW.congr hkw) (fun _ _ => rfl) hkeep

/-- **`WQ` with more terms' blocks.** -/
theorem At2.wqV {B : Cut2} {XB : List Nat} {V' : BlkV}
    {Q : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState}
    (hB : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) B (BaseE rt S σ0 m0 a XB B (WQ a V Q)) g st (rtRel σ0.own))
    (hV : ∀ d, LV V d → LV V' d) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) B (BaseE rt S σ0 m0 a XB B (WQ a V' Q)) g st (rtRel σ0.own) := by
  obtain ⟨hdf, hargs, σ, L, hs, hreg, hq, h1, h2, h3⟩ := hB.p
  exact { hB with p := ⟨hdf, hargs, σ, L, hs, hreg, hq, h1, h2, hV _ h3⟩ }

/-- `BaseE` with `WQ` is `BaseE` with the facts and `WV`. -/
theorem At2.unwq {A : Cut2} {XA : List Nat}
    {Q : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A (BaseE rt S σ0 m0 a XA A (WQ a V Q)) g st (rtRel σ0.own)) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A (BaseE rt S σ0 m0 a XA A Q) g st (rtRel σ0.own) ∧
      WV a V g st.data.dmem := by
  obtain ⟨hdf, hargs, σ, L, hs, hreg, hq, hwv⟩ := hA.p
  exact ⟨{ hA with p := ⟨hdf, hargs, σ, L, hs, hreg, hq⟩ }, hwv⟩

/-- **`WQB` from `WQ`** and the side's `β` in ghosts 1142 to 1144. -/
theorem At2.wqb {B : Cut2} {XB : List Nat} {s : Nat}
    {Q : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState}
    (hB : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) B (BaseE rt S σ0 m0 a XB B (WQ a V Q)) g st (rtRel σ0.own))
    (hβ : LimbsAt (betaOf a s) g 1142) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) B (BaseE rt S σ0 m0 a XB B (WQB a V s Q)) g st (rtRel σ0.own) := by
  obtain ⟨hdf, hargs, σ, L, hs, hreg, hq⟩ := hB.p
  exact { hB with p := ⟨hdf, hargs, σ, L, hs, hreg, hq, hβ⟩ }

/-- `WQB` is `WQ` and the side's `β`. -/
theorem At2.unwqb {A : Cut2} {XA : List Nat} {s : Nat}
    {Q : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A (BaseE rt S σ0 m0 a XA A (WQB a V s Q)) g st (rtRel σ0.own)) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A (BaseE rt S σ0 m0 a XA A (WQ a V Q)) g st (rtRel σ0.own) ∧
      LimbsAt (betaOf a s) g 1142 := by
  obtain ⟨hdf, hargs, σ, L, hs, hreg, hq, hβ⟩ := hA.p
  exact ⟨{ hA with p := ⟨hdf, hargs, σ, L, hs, hreg, hq⟩ }, hβ⟩

omit [Host] in
/-- A challenge's limbs in three other ghosts that agree with them. -/
theorem LimbsAt.of3 {x : E} {g g' : Nat → BitVec 64} {v w : Nat} (h : LimbsAt x g w)
    (h0 : g' v = g w) (h1 : g' (v + 1) = g (w + 1)) (h2 : g' (v + 2) = g (w + 2)) : LimbsAt x g' v :=
  LimbsAt.move h fun kk hk => by
    rcases (by omega : kk = 0 ∨ kk = 1 ∨ kk = 2) with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
end

end

end ProverAsm.Bus.X64.Balance.Steps
