module

public import ProverAsm.Bus.X64.Balance.Share.Pairs
import all ProverAsm.Bus.X64.Balance.Share.Walks
import ProverAsm.Bus.X64.Balance.ShapeKit
import ProverAsm.Bus.X64.Balance.LayoutsPre
import ProverAsm.Bus.X64.Balance.CutRows
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The push block with a column of the bytecode (directives 5321 to 5435)

The code walks the push side's blocks, and of each its coordinates, to the first coordinate that is a column of the bytecode. It is in the third block, so the search ends there and never at the `expect`.

- `Pre`: `Ctx` with the number of the bytecode's columns and the weights `w`, which the rest of this stretch reads.
- `coord_bytes`: the coordinates are inputs. `inputSeen`: a region of the inputs as a template's.
- `found_step`: from the end of the sides' loop (`AtClaims`) to the third block (`AtFound`).
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Model.Bus.Balance ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open ProverAsm.Contract.Whir (CallKept)
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Bus.X64.Balance.Share
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Prover
open LeanVM.Protocol.Verifier (busBits ColumnClaim)

set_option Elab.async false

@[expose] public section

/-- **What each cut of this stretch keeps**: `Ctx`, and what only this stretch reads. -/
structure Pre [Kraken.Labels] (c : Call) (F : Fix) (z : BitVec 64 × Nat) (Fs : Nat → FormBufs) (Cs : ClaimBufs) (pv : VecHdr) (s : BusState) (sp : Sponge) (bytes : List UInt8) (σ' : RtState) (lines : Nat → BitVec 64 × Nat)
    (X : List (BitVec 64 × Nat)) (m : MachineData) : Prop where
  ctx : Ctx c F z Fs Cs pv s sp bytes σ' lines X m
  nPub : FW c m 1096 16
  w : EsAt m.dmem F.w s.w
  wLen : s.w.length = 16

/-- The word that says a coordinate's form. -/
def coordTag : Model.Bus.Balance.Coord → Nat
  | .const _ => 0 | .col _ => 1 | .scaled _ _ => 2 | .prod _ _ _ => 3 | .index => 4 | .publicCol _ => 5 | .sum _ => 6

/-- The bytecode's block of the push side, and its coordinates. -/
def theBlock (c : Call) : Model.Bus.Balance.Block := bytecodeBlock c.a.L.logBytecode (.const 1)

/-- **The bytecode's block in the inputs**: its coordinates are at `p`; its three words, its coordinates' tags and the columns' numbers are the inputs' bytes. -/
structure BlockPlace [Kraken.Labels] (c : Call) (p : BitVec 64) : Prop where
  wrap : NoWrap p (32 * 16)
  words : ∀ d : DataMem, (∀ p, c.a.inputs p → d.get? p = c.m0.dmem.get? p) → UsizeAt d (off (off (reg c.m0 .rsi) (40 * 2)) 8) p.toNat ∧ UsizeAt d (off (off (reg c.m0 .rsi) (40 * 2)) 16) 16 ∧
    UsizeAt d (off (off (reg c.m0 .rsi) (40 * 2)) 24) c.a.L.logBytecode ∧ CoordsAt d p (theBlock c).coords
  inp : ∀ j (hj : j < (theBlock c).coords.length), (∀ t < 8, c.a.inputs (off p (32 * j) + BitVec.ofNat 64 t)) ∧ ∀ s, (theBlock c).coords[j] = .publicCol s → ∀ t < 16, c.a.inputs (off p (32 * j) + BitVec.ofNat 64 t)

/-- **The bytecode's block is found** (directive 5435): its address in RAX, its coordinates `p` in R14, their number in R13, `ζ`'s buffer in RBX and its length in RDX. -/
structure AtFound [Kraken.Labels] (c : Call) (F : Fix) (z : BitVec 64 × Nat) (Fs : Nat → FormBufs) (Cs : ClaimBufs) (pv : VecHdr) (s : BusState) (sp : Sponge) (bytes : List UInt8) (σ' : RtState) (lines : Nat → BitVec 64 × Nat)
    (p : BitVec 64) (m : MachineData) : Prop where
  pre : Pre c F z Fs Cs pv s sp bytes σ' lines [] m
  rax : reg m .rax = off (reg c.m0 .rsi) (40 * 2)
  rbx : reg m .rbx = z.1
  rdx : reg m .rdx = BitVec.ofNat 64 s.point.length
  r14 : reg m .r14 = p
  r13 : reg m .r13 = BitVec.ofNat 64 16

end

public section

theorem coordTag_lt (x : Model.Bus.Balance.Coord) : coordTag x < 7 := by cases x <;> exact Nat.lt_of_sub_eq_succ rfl

theorem coordTag_at {d : DataMem} {a : BitVec 64} {x : Model.Bus.Balance.Coord} (h : CoordAt d a x) : UsizeAt d a (coordTag x) := by
  cases x <;> simp only [ProverAsm.Contract.Bus.Balance.CoordAt] at h <;> first | exact h | exact h.1

theorem coords_get {d : DataMem} : ∀ {p : BitVec 64} {cs : List Model.Bus.Balance.Coord} {j : Nat} (_ : CoordsAt d p cs) (hj : j < cs.length), CoordAt d (off p (32 * j)) cs[j]
  | p, x :: cs, 0, h, _ => by
    rw [CoordsAt] at h
    show CoordAt d (p + BitVec.ofNat 64 0) x
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact h.1
  | p, x :: cs, j + 1, h, hj => by
    rw [CoordsAt] at h
    have := coords_get h.2 (j := j) (by simpa using hj)
    rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add, show 32 + 32 * j = 32 * (j + 1) by omega] at this
    exact this

section
variable [Kraken.Labels] {c : Call} {σ' σ'' : RtState} {lines lines'' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {δ : Nat} {m m' : MachineData}

/-- The blocks of the push side in a memory that has the inputs. -/
theorem AtEntry.pushAt (hE : AtEntry c) {d : DataMem} (h : ∀ p, c.a.inputs p → d.get? p = c.m0.dmem.get? p) : ProverAsm.Contract.Bus.Balance.BlocksAt d (reg c.m0 .rsi) (sidesOf c.a.L).1 := (hE.call.inputs.stable d h).1

/-- A byte that each memory with the inputs has is an input's. -/
theorem AtEntry.input_of (_hE : AtEntry c) {q : BitVec 64} (h : ∀ d : DataMem, (∀ p, c.a.inputs p → d.get? p = c.m0.dmem.get? p) → (d.get? q).isSome) : c.a.inputs q := Classical.byContradiction fun hn ↦ by
  have := h (c.m0.dmem.erase q) fun p hp ↦ by
    rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_erase, Std.ExtHashMap.get?_eq_getElem?]
    split
    · rename_i he
      exact absurd (show c.a.inputs q by rw [show q = p from eq_of_beq he]; exact hp) hn
    · rfl
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_erase_self] at this
  cases this

/-- **The coordinates of a push block**: their buffer `p`, in every memory with the inputs, and the first 16 bytes of each, or the 8 of its tag, are inputs. -/
theorem AtEntry.coords (hE : AtEntry c) {i : Nat} (hi : i < (sidesOf c.a.L).1.length) : ∃ p, NoWrap p (32 * (sidesOf c.a.L).1[i].coords.length) ∧ (∀ d : DataMem, (∀ p, c.a.inputs p → d.get? p = c.m0.dmem.get? p) →
      UsizeAt d (off (off (reg c.m0 .rsi) (40 * i)) 8) p.toNat ∧ UsizeAt d (off (off (reg c.m0 .rsi) (40 * i)) 16) (sidesOf c.a.L).1[i].coords.length ∧
      UsizeAt d (off (off (reg c.m0 .rsi) (40 * i)) 24) (sidesOf c.a.L).1[i].kappa ∧ CoordsAt d p (sidesOf c.a.L).1[i].coords) ∧
    ∀ j (hj : j < (sidesOf c.a.L).1[i].coords.length), (∀ t < 8, c.a.inputs (off p (32 * j) + BitVec.ofNat 64 t)) ∧ ∀ s, (sidesOf c.a.L).1[i].coords[j] = .publicCol s → ∀ t < 16, c.a.inputs (off p (32 * j) + BitVec.ofNat 64 t) := by
  obtain ⟨⟨p, hv, hw, hc⟩, hk⟩ := hE.pushAt (fun _ _ ↦ rfl) i hi
  have hside : ∀ o, o + 8 ≤ 40 → ∀ t < 8, c.a.inputs (off (off (reg c.m0 .rsi) (40 * i)) o + BitVec.ofNat 64 t) := fun o ho t ht ↦ by
    have := side_inputs hE.call.inputs (l := 0) (by decide) (i := 40 * i + (o + t)) (by show _ < 40 * (sidesOf c.a.L).1.length; omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.ofNat_add o t, ← BitVec.add_assoc] at this
    exact this
  have all : ∀ d : DataMem, (∀ p, c.a.inputs p → d.get? p = c.m0.dmem.get? p) →
      UsizeAt d (off (off (reg c.m0 .rsi) (40 * i)) 8) p.toNat ∧ UsizeAt d (off (off (reg c.m0 .rsi) (40 * i)) 16) (sidesOf c.a.L).1[i].coords.length ∧
      UsizeAt d (off (off (reg c.m0 .rsi) (40 * i)) 24) (sidesOf c.a.L).1[i].kappa ∧ CoordsAt d p (sidesOf c.a.L).1[i].coords := fun d hd ↦ by
    obtain ⟨⟨p', ⟨cap, -, v1, v2, -⟩, -, v4⟩, v5, -⟩ := hE.pushAt hd i hi
    have hp : p' = p := by
      obtain ⟨cap', -, u1, -⟩ := hv
      have := ProverAsm.Contract.Layout.usize_unique v1 (UsizeAt.of_eq u1 fun t ht ↦ hd _ (hside 8 (by decide) t ht))
      exact BitVec.eq_of_toNat_eq this
    subst hp
    exact ⟨v1, v2, v5, v4⟩
  have some8 : ∀ {d : DataMem} {a : BitVec 64} {v : Nat}, UsizeAt d a v → ∀ t < 8, (d.get? (a + BitVec.ofNat 64 t)).isSome := fun h t ht ↦ by rw [bytes_of_usizeAt h t ht]; rfl
  refine ⟨p, hw, all, fun j hj ↦ ⟨fun t ht ↦ hE.input_of fun d hd ↦ some8 (coordTag_at (coords_get (all d hd).2.2.2 hj)) t ht, fun s hs t ht ↦ hE.input_of fun d hd ↦ ?_⟩⟩
  have := coords_get (all d hd).2.2.2 hj
  rw [hs] at this
  simp only [ProverAsm.Contract.Bus.Balance.CoordAt] at this
  by_cases h8 : t < 8
  · exact some8 this.1 t h8
  · have h1 := some8 this.2 (t - 8) (by omega)
    rwa [off, off, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, show 32 * j + (8 + (t - 8)) = 32 * j + t by omega, BitVec.ofNat_add, ← BitVec.add_assoc] at h1

/-- **A region of the inputs**, as a template asks it. -/
theorem inputSeen (hE : AtEntry c) (h : Body c σ' lines own δ m) {b : BitVec 64} {n : Nat} (hn : 0 < n) (hw : NoWrap b n) (hi : ∀ t < n, c.a.inputs (b + BitVec.ofNat 64 t)) : Seen c.S c.m0 64 m.dmem (b, n) := by
  have hq : ∀ q, InRange b n q → c.a.inputs q := fun q hq ↦ by
    obtain ⟨t, ht, rfl⟩ := exists_off hq
    exact hi t ht
  refine ⟨hn, hw, fun t ht ↦ ?_, fun q h1 ↦ (hE.call.inputs.apart q (hq q h1)).2.2.1, fun t ht h1 ↦ (hE.call.inputs.apart _ (hq _ h1)).1 ⟨_, List.mem_cons_self, inRange_lt' ht⟩⟩
  rw [h.inputs hE (hi t ht)]
  exact (hE.call.inputs.apart _ (hi t ht)).2.2.2

theorem push_nw (hE : AtEntry c) : NoWrap (reg c.m0 .rsi) (40 * (sidesOf c.a.L).1.length) := side_nw hE.call.inputs (l := 0) (by decide)

theorem push_slot_nw (hE : AtEntry c) {i : Nat} (hi : i < (sidesOf c.a.L).1.length) : NoWrap (off (reg c.m0 .rsi) (40 * i)) 40 := by
  have h := push_nw hE
  unfold NoWrap at h ⊢
  rw [off, toNat_add_ofNat _ _ (by omega)]
  omega

theorem push_in (hE : AtEntry c) {i t : Nat} (hi : i < (sidesOf c.a.L).1.length) (ht : t < 40) : c.a.inputs (off (reg c.m0 .rsi) (40 * i) + BitVec.ofNat 64 t) := by
  have := side_inputs hE.call.inputs (l := 0) (by decide) (i := 40 * i + t) (by show _ < 40 * (sidesOf c.a.L).1.length; omega)
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

omit [Kraken.Labels] in
theorem shl5 (n : Nat) : BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 5) = BitVec.ofNat 64 (32 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp [BinOp.apply, low, ext, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, shiftCount, shiftMask, Nat.mul_comm]

omit [Kraken.Labels] in
/-- The point's buffer and length, in the frame. -/
theorem point_ptr {z : BitVec 64 × Nat} {zeta : List E} (h : PointOk c z zeta m) : FW c m 1400 z.1.toNat := by
  obtain ⟨⟨⟨cap, -, h1, -⟩, -⟩, -⟩ := h
  rw [bf_off] at h1
  exact wordAt_of_usizeAt h1

omit [Kraken.Labels] in
theorem point_len {z : BitVec 64 × Nat} {zeta : List E} (h : PointOk c z zeta m) : FW c m 1408 zeta.length := by
  obtain ⟨⟨⟨cap, -, -, h1, -⟩, -⟩, -⟩ := h
  rw [bf_off] at h1
  exact wordAt_of_usizeAt h1

end

section
variable [Host] {k : Nat} {c : Call} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {st st' : MachineState} {F : Fix} {z : BitVec 64 × Nat} {Fs : Nat → FormBufs} {Cs : ClaimBufs} {pv : VecHdr} {s : BusState} {sp : Sponge} {bytes : List UInt8}
  {X wb bs rs : List (BitVec 64 × Nat)} {A : Cut2} {vs : List (BitVec 64)} {lf : Leaf}

/-- **`Pre` over a step** that leaves its blocks and its words. -/
theorem Pre.keep {σ'' : RtState} {lines'' : Nat → BitVec 64 × Nat} {m m' : MachineData} {pv' : VecHdr} {sp' : Sponge} {bytes' : List UInt8} {X' : List (BitVec 64 × Nat)} {L : List (Nat × Nat)}
    (hE : AtEntry c) (h : Pre c F z Fs Cs pv s sp bytes σ' lines X m) (hb : Body c σ'' lines'' (psBlocks c pv' ++ (rest0 c F z Fs Cs s ++ X')) 0 m') (hs : Sent c pv' sp' bytes' σ'' m')
    (hst : Stay c L (rest0 c F z Fs Cs s) m m') (hc : (ctxClear L && clear L 1096) = true) : Pre c F z Fs Cs pv' s sp' bytes' σ'' lines'' X' m' := by
  rw [Bool.and_eq_true] at hc
  refine ⟨h.ctx.keep hE hb hs hst hc.1, hst.fw h.nPub hc.2 (by omega), (Eqs.ofOwn hst.own (.inr ⟨(F.w, 384), ?_, rfl, by rw [h.wLen]⟩)).es h.w, h.wLen⟩
  simp only [rest0, Fix.blocks, Fix.blocks0, List.mem_append, List.mem_cons]
  tauto

/-- **`Pre` at a leaf that stays in the body.** -/
theorem Pre.walk (hE : AtEntry c) (hS : 2464 ≤ c.S) (h : Pre c F z Fs Cs pv s sp bytes σ' lines X st.data) (hrs : A.regions (ghosts c.m0 2456 vs) = frameReg c.m0 2456 64 :: rs) (hr : AllOf (Seen c.S c.m0 64 st.data.dmem) rs)
    (hpw : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hl : lf.Holds (A.envAt k (ghosts c.m0 2456 vs) st.data) k st') (hsp : lf.S.reg .rsp = some (.ptr 0 ((8 : Nat) : Int))) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin lf.S lim = true) (hlim : ∀ p ∈ lim, (p.1 = 0 ∧ p.2.2 ≤ 2416) ∨ (p.1 ≠ 0 ∧ ∀ b n, (A.regions (ghosts c.m0 2456 vs))[p.1]? = some (b, n) → p.2.2 ≤ n ∧ ∀ q, InRange b n q → InRegions wb q))
    (hwo : ∀ b ∈ wb, b ∈ X) (hbs : ∀ b ∈ bs, b ∈ X ∧ b ∉ wb) (hc : (ctxClear (frOf lim) && clear (frOf lim) 1096) = true) :
    Pre c F z Fs Cs pv s sp bytes σ' lines X st'.data ∧ Stay c (frOf lim) bs st.data st'.data := by
  obtain ⟨h1, h2, h3⟩ := h.ctx.leaf (δ' := 0) hE hS hrs hr hpw hl hsp rfl hw hlim hwo hbs
  exact ⟨h.keep hE h1 h2 (h3.sub fun b hb ↦ List.mem_append_right _ (List.mem_append_left _ hb)) hc, h3.sub fun b hb ↦ List.mem_append_right _ (List.mem_append_right _ hb)⟩

/-- **A block's start** (directive 5328), block `i`. -/
structure AtBlk (c : Call) (F : Fix) (z : BitVec 64 × Nat) (Fs : Nat → FormBufs) (Cs : ClaimBufs) (pv : VecHdr) (s : BusState) (sp : Sponge) (bytes : List UInt8) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (i : Nat) (m : MachineData) : Prop where
  pre : Pre c F z Fs Cs pv s sp bytes σ' lines [] m
  rbx : reg m .rbx = z.1
  rdx : reg m .rdx = BitVec.ofNat 64 s.point.length
  next : FW c m 208 (off (reg c.m0 .rsi) (40 * i)).toNat
  stop : FW c m 728 (off (reg c.m0 .rsi) (40 * (sidesOf c.a.L).1.length)).toNat

/-- **Coordinate `j` of block `i` is next** (directive 5337). -/
structure AtScan (c : Call) (F : Fix) (z : BitVec 64 × Nat) (Fs : Nat → FormBufs) (Cs : ClaimBufs) (pv : VecHdr) (s : BusState) (sp : Sponge) (bytes : List UInt8) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (i n j : Nat) (p : BitVec 64) (m : MachineData) : Prop where
  blk : AtBlk c F z Fs Cs pv s sp bytes σ' lines (i + 1) m
  rax : reg m .rax = off (reg c.m0 .rsi) (40 * i)
  r14 : reg m .r14 = p
  r13 : reg m .r13 = BitVec.ofNat 64 n
  rcx : reg m .rcx = BitVec.ofNat 64 (32 * n)
  rsi : reg m .rsi = BitVec.ofNat 64 (32 * j)

omit [Host] in
theorem ofNat_inj64 {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have := congrArg BitVec.toNat h
  rwa [BackWalks.ofNat_lt ha, BackWalks.ofNat_lt hb] at this

omit [Host] in
theorem cmp_eq64 {x y : BitVec 64} {b : Bool} (h : CmpOp.apply .eq .W64 x y = b) : b = decide (x = y) := by
  rw [← h]
  simp only [CmpOp.apply, low_W64]
  by_cases hx : x = y <;> simp [hx]

omit [Host] in
/-- Two places of a slice are not one. -/
theorem slot_ne {b : BitVec 64} {i n : Nat} (h : NoWrap b (40 * n)) (hi : i < n) : off b (40 * i) ≠ off b (40 * n) := fun he ↦ by
  have h1 : b.toNat + 40 * n ≤ 2 ^ 64 := h
  have h2 : 40 * n < 2 ^ 64 := by omega
  have := ofNat_inj64 (by omega) h2 ((BitVec.add_right_inj b).mp he)
  omega

omit [Host] in
theorem tag_five {v : Nat} (hv : v < 7) : CmpOp.apply .eq .W32 (UnOp.apply (.bytes 0 4) .W64 (BitVec.ofNat 64 v)) (BitVec.ofNat 64 5) = decide (v = 5) := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by omega
  all_goals simp [CmpOp.apply, UnOp.apply, low, Sym.bytesOf]

omit [Host] in
/-- A word that the inputs have, now. -/
theorem input_word [Kraken.Labels] {m : MachineData} {own : List (BitVec 64 × Nat)} {δ v : Nat} {a : BitVec 64} (hE : AtEntry c) (h : Body c σ' lines own δ m) (ha : ∀ t < 8, c.a.inputs (a + BitVec.ofNat 64 t)) (hv : UsizeAt c.m0.dmem a v) : WordAt m.dmem a 8 v :=
  wordAt_of_usizeAt (UsizeAt.of_eq hv fun t ht ↦ h.inputs hE (ha t ht))

/-- **A coordinate is looked at** (directives 5337 to 5343): a column of the bytecode ends the search. -/
theorem scan_one (hE : AtEntry c) (hS : 2464 ≤ c.S) (hp : Placed balanceCode k) {i n j : Nat} {p : BitVec 64} {v : Nat} (h : AtScan c F z Fs Cs pv s sp bytes σ' lines i n j p st.data) (hj : j < n) (hw : NoWrap p (32 * n)) (hn : n ≤ 2 ^ 32) (hv : v < 7)
    (hin : ∀ t < 8, c.a.inputs (off p (32 * j) + BitVec.ofNat 64 t)) (ht : UsizeAt c.m0.dmem (off p (32 * j)) v) (hpc : st.pc = Host.addrOf (k + 5337)) :
    Eventually (step1 Host.exe) (fun st' ↦ AtScan c F z Fs Cs pv s sp bytes σ' lines i n (j + 1) p st'.data ∧ st'.pc = Host.addrOf (k + if v = 5 then 5435 else 5337)) st := by
  have hwn : p.toNat + 32 * n ≤ 2 ^ 64 := hw
  have hwj : NoWrap (off p (32 * j)) 8 := by
    unfold NoWrap
    rw [off, toNat_add_ofNat _ _ (by omega)]
    omega
  have l1 : 32 * n < 2 ^ 64 := by omega
  have l2 : 32 * j < 2 ^ 64 := by omega
  have l3 : v < 2 ^ 64 := by omega
  let e0 : BitVec 64 := off (reg c.m0 .rsi) (40 * (sidesOf c.a.L).1.length)
  let e1 : BitVec 64 := off (reg c.m0 .rsi) (40 * (i + 1))
  let ze : BitVec 64 := BitVec.ofNat 64 s.point.length
  let ca : BitVec 64 := off p (32 * j)
  let tg : BitVec 64 := BitVec.ofNat 64 v
  let vs : List (BitVec 64) := [off (reg c.m0 .rsi) (40 * i), e0, e1, z.1, ze, BitVec.ofNat 64 (32 * n), BitVec.ofNat 64 (32 * j), p, BitVec.ofNat 64 n]
  let vt : List (BitVec 64) := [off (reg c.m0 .rsi) (40 * i), ca, 0, z.1, ze, BitVec.ofNat 64 (32 * n), BitVec.ofNat 64 (32 * j), p, BitVec.ofNat 64 n, 0, tg]
  have hb := h.blk.pre.ctx.body
  have hrs : Share.atS0.regions (ghosts c.m0 2456 vs) = frameReg c.m0 2456 64 :: [] := rfl
  refine hb.go (A := Share.atS0) (vs := vs) hE hS hp Share.wS0 hrs trivial .nil hpc ⟨hb.call.rsp.trans (body_rsp 2456), h.blk.rbx, h.blk.rdx, h.rax, h.r14, h.r13, h.rcx, h.rsi, trivial⟩ ⟨⟨rfl, fwin h.blk.next rfl⟩, ⟨rfl, fwin h.blk.stop rfl⟩, trivial⟩
    trivial trivial trivial trivial ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' hl _ ↦ ?_, fun st' hl _ ↦ ?_, fun st' hl _ ↦ ?_, trivial⟩
  · have := of_decide_eq_true (cmp_eq64 hl.2.1.2.1).symm
    exact absurd (ofNat_inj64 l1 l2 this) (by clear * - hj; omega)
  · have := of_decide_eq_true (cmp_eq64 hl.2.1.2.1).symm
    exact absurd (ofNat_inj64 l1 l2 this) (by clear * - hj; omega)
  obtain ⟨g1, g2⟩ := h.blk.pre.walk (wb := []) (bs := []) (lim := []) hE hS hrs trivial .nil hl (by decide +kernel) (by decide +kernel) (fun p hp ↦ by cases hp) (fun b hb ↦ by cases hb) (fun b hb ↦ by cases hb) (by decide)
  have hb := g1.ctx.body
  have hrs : Share.atS1.regions (ghosts c.m0 2456 vt) = frameReg c.m0 2456 64 :: [(ca, 8)] := rfl
  have hr : AllOf (Seen c.S c.m0 64 st'.data.dmem) [(ca, 8)] := ⟨inputSeen hE hb (by decide) hwj hin, trivial⟩
  have vv : (BitVec.ofNat 64 v).toNat = v := BackWalks.ofNat_lt l3
  refine hb.go (A := Share.atS1) (vs := vt) hE hS hp Share.wS1 hrs hr (List.pairwise_singleton _ _) hl.2.2
    ⟨hb.call.rsp.trans (body_rsp 2456), tmpl_reg (st := st) hl (v := .var 21) (by decide +kernel), tmpl_reg (st := st) hl (v := .var 22) (by decide +kernel), tmpl_reg (st := st) hl (v := .var 18) (by decide +kernel),
      tmpl_reg (st := st) hl (v := .var 25) (by decide +kernel), tmpl_reg (st := st) hl (v := .var 26) (by decide +kernel), tmpl_reg (st := st) hl (v := .var 23) (by decide +kernel), tmpl_reg (st := st) hl (v := .var 24) (by decide +kernel), trivial⟩
    ⟨⟨rfl, ?_⟩, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial ⟨trivial, trivial, trivial⟩ ?_
  · show WordAt st'.data.dmem (off p (32 * j) + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 v).toNat
    rw [vv, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact input_word hE hb hin ht
  · show BinOp.apply .add .W64 p (BitVec.ofNat 64 (32 * j)) = off p (32 * j) + BitVec.ofInt 64 0
    rw [add64, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, off]
  have tq : ∀ b, (CmpOp.apply .eq .W32 (UnOp.apply (.bytes 0 4) .W64 (BitVec.ofNat 64 v)) (BitVec.ofNat 64 5)) = b → b = decide (v = 5) := fun b hb ↦ hb.symm.trans (tag_five hv)
  have key : ∀ (lf : Leaf) (st2 : MachineState), lf.Holds (Share.atS1.envAt k (ghosts c.m0 2456 vt) st'.data) k st2 → lf.S = Share.wS1.S0 → AtScan c F z Fs Cs pv s sp bytes σ' lines i n (j + 1) p st2.data := fun lf st2 hl2 hS' ↦ by
    obtain ⟨q1, q2⟩ := g1.walk (wb := []) (bs := []) (lim := []) hE hS hrs hr (List.pairwise_singleton _ _) hl2 (by rw [hS']; decide +kernel) (by rw [hS']; decide +kernel) (fun p hp ↦ by cases hp) (fun b hb ↦ by cases hb) (fun b hb ↦ by cases hb) (by decide)
    refine ⟨⟨q1, tmpl_reg (st := st') hl2 (v := .var 21) (by rw [hS']; decide +kernel), tmpl_reg (st := st') hl2 (v := .var 22) (by rw [hS']; decide +kernel), q2.fw (g2.fw h.blk.next (by decide) (by omega)) (by decide) (by omega), q2.fw (g2.fw h.blk.stop (by decide) (by omega)) (by decide) (by omega)⟩,
      tmpl_reg (st := st') hl2 (v := .var 18) (by rw [hS']; decide +kernel), tmpl_reg (st := st') hl2 (v := .var 25) (by rw [hS']; decide +kernel), tmpl_reg (st := st') hl2 (v := .var 26) (by rw [hS']; decide +kernel), tmpl_reg (st := st') hl2 (v := .var 23) (by rw [hS']; decide +kernel),
      (tmpl_reg (st := st') hl2 (v := .bin .add .W64 (.var 24) (.lit 32)) (by rw [hS']; decide +kernel)).trans ?_⟩
    show BinOp.apply .add .W64 (BitVec.ofNat 64 (32 * j)) (BitVec.ofNat 64 32) = _
    rw [add64, ← BitVec.ofNat_add, Nat.mul_add]
  refine ⟨fun st2 hl2 _ ↦ .done _ ⟨key _ _ hl2 rfl, ?_⟩, fun st2 hl2 _ ↦ .done _ ⟨key _ _ hl2 rfl, ?_⟩, trivial⟩
  · have h5 := tq false ((Bool.not_eq_true' _).mp hl2.2.1.1)
    rw [ite_eq_right (of_decide_eq_false h5.symm)]
    exact hl2.2.2
  · have h5 := tq true ((Bool.not_eq_false' _).mp hl2.2.1.1)
    rw [ite_eq_left (of_decide_eq_true h5.symm)]
    exact hl2.2.2

/-- **The coordinates up to a column of the bytecode**, or to the block's end, are looked at. -/
theorem scan_run (hE : AtEntry c) (hS : 2464 ≤ c.S) (hp : Placed balanceCode k) {i : Nat} {p : BitVec 64} {cs : List Model.Bus.Balance.Coord} (hw : NoWrap p (32 * cs.length)) (hn : cs.length ≤ 2 ^ 32)
    (hin : ∀ j < cs.length, ∀ t < 8, c.a.inputs (off p (32 * j) + BitVec.ofNat 64 t)) (hc : CoordsAt c.m0.dmem p cs) {e : Nat} (he : e ≤ cs.length) (hne : ∀ j (h : j < cs.length), j < e → coordTag cs[j] ≠ 5) :
    ∀ (d j : Nat) (_ : j + d = e) {st : MachineState} (_ : AtScan c F z Fs Cs pv s sp bytes σ' lines i cs.length j p st.data) (_ : st.pc = Host.addrOf (k + 5337)),
      Eventually (step1 Host.exe) (fun st' ↦ AtScan c F z Fs Cs pv s sp bytes σ' lines i cs.length e p st'.data ∧ st'.pc = Host.addrOf (k + 5337)) st
  | 0, j, hj, st, h, hpc => .done _ ⟨by rwa [← hj], hpc⟩
  | d + 1, j, hj, st, h, hpc => by
    have hl : j < cs.length := by omega
    refine (scan_one hE hS hp h hl hw hn (coordTag_lt cs[j]) (hin j hl) (coordTag_at (coords_get hc hl)) hpc).bind fun st' ⟨h1, h2⟩ ↦ ?_
    rw [ite_eq_right (hne j hl (by omega))] at h2
    exact scan_run hE hS hp hw hn hin hc he hne d (j + 1) (by omega) h1 h2

/-- **A block's head** (directives 5328 to 5336). -/
theorem scan_head (hE : AtEntry c) (hS : 2464 ≤ c.S) (hp : Placed balanceCode k) {i : Nat} (h : AtBlk c F z Fs Cs pv s sp bytes σ' lines i st.data) (hi : i < (sidesOf c.a.L).1.length) {p : BitVec 64}
    (hc : ∀ d : DataMem, (∀ p, c.a.inputs p → d.get? p = c.m0.dmem.get? p) → UsizeAt d (off (off (reg c.m0 .rsi) (40 * i)) 8) p.toNat ∧ UsizeAt d (off (off (reg c.m0 .rsi) (40 * i)) 16) (sidesOf c.a.L).1[i].coords.length ∧
      UsizeAt d (off (off (reg c.m0 .rsi) (40 * i)) 24) (sidesOf c.a.L).1[i].kappa ∧ CoordsAt d p (sidesOf c.a.L).1[i].coords) (hpc : st.pc = Host.addrOf (k + 5328)) :
    Eventually (step1 Host.exe) (fun st' ↦ AtScan c F z Fs Cs pv s sp bytes σ' lines i (sidesOf c.a.L).1[i].coords.length 0 p st'.data ∧ st'.pc = Host.addrOf (k + 5337)) st := by
  obtain ⟨w1, w2, w3, -⟩ := hc st.data.dmem fun q hq ↦ h.pre.ctx.body.inputs hE hq
  have hb := h.pre.ctx.body
  have f2 := wordAt_of_usizeAt w2
  have f3 := wordAt_of_usizeAt w3
  rw [← BackWalks.ofNat_lt w2.1] at f2
  rw [← BackWalks.ofNat_lt w3.1] at f3
  let L := (sidesOf c.a.L).1.length
  let n := (sidesOf c.a.L).1[i].coords.length
  let κ := (sidesOf c.a.L).1[i].kappa
  let vs : List (BitVec 64) := [off (reg c.m0 .rsi) (40 * i), off (reg c.m0 .rsi) (40 * L), 0, z.1, BitVec.ofNat 64 s.point.length, 0, 0, p, BitVec.ofNat 64 n, BitVec.ofNat 64 κ]
  have hrs : atB0.regions (ghosts c.m0 2456 vs) = frameReg c.m0 2456 64 :: [(off (reg c.m0 .rsi) (40 * i), 40)] := rfl
  have hr : AllOf (Seen c.S c.m0 64 st.data.dmem) [(off (reg c.m0 .rsi) (40 * i), 40)] := ⟨inputSeen hE hb (by decide) (push_slot_nw hE hi) fun t ht ↦ push_in hE hi ht, trivial⟩
  refine hb.go (A := atB0) (vs := vs) hE hS hp Share.wB0 hrs hr (List.pairwise_singleton _ _) hpc ⟨hb.call.rsp.trans (body_rsp 2456), h.rbx, h.rdx, trivial⟩
    ⟨⟨rfl, fwin (x := off (reg c.m0 .rsi) (40 * i) + BitVec.ofInt 64 0) h.next (by rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])⟩, ⟨rfl, fwin h.stop rfl⟩, ⟨rfl, wordAt_of_usizeAt w1⟩,
      ⟨rfl, f2⟩, ⟨rfl, f3⟩, trivial⟩
    trivial trivial trivial trivial ⟨trivial, trivial⟩ ⟨fun st' hl _ ↦ .done _ ⟨?_, hl.2.2⟩, trivial⟩
  obtain ⟨q1, q2⟩ := h.pre.walk (wb := []) (bs := []) (lim := [(0, 216, 224)]) hE hS hrs hr (List.pairwise_singleton _ _) hl (by decide +kernel) (by decide +kernel) (fun p hp ↦ .inl (by rw [List.mem_singleton.mp hp]; decide)) (fun b hb ↦ by cases hb) (fun b hb ↦ by cases hb) (by decide)
  refine ⟨⟨q1, tmpl_reg (st := st) hl (v := .var 21) (by decide +kernel), tmpl_reg (st := st) hl (v := .var 22) (by decide +kernel), fwout hrs hl (x := .ptr 1 40) (by decide +kernel) ?_, q2.fw h.stop (by decide) (by omega)⟩,
    (tmpl_reg (st := st) hl (v := .ptr 1 0) (by decide +kernel)).trans ?_, tmpl_reg (st := st) hl (v := .var 25) (by decide +kernel), tmpl_reg (st := st) hl (v := .var 26) (by decide +kernel), (tmpl_reg (st := st) hl (v := .bin .shl .W64 (.var 26) (.lit 5)) (by decide +kernel)).trans ?_,
    tmpl_reg (st := st) hl (v := .lit 0) (by decide +kernel)⟩
  · show (off (reg c.m0 .rsi) (40 * i) + BitVec.ofInt 64 40).toNat = _
    rw [off, off, BitVec.add_assoc, show BitVec.ofInt 64 40 = BitVec.ofNat 64 40 by decide, ← BitVec.ofNat_add, Nat.mul_add]
  · show off (reg c.m0 .rsi) (40 * i) + BitVec.ofInt 64 0 = _
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · show BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 5) = BitVec.ofNat 64 (32 * n)
    exact shl5 n

/-- **A block with no column of the bytecode**, and not the last, is passed. -/
theorem scan_skip (hE : AtEntry c) (hS : 2464 ≤ c.S) (hp : Placed balanceCode k) {i : Nat} (h : AtBlk c F z Fs Cs pv s sp bytes σ' lines i st.data) (hi : i + 1 < (sidesOf c.a.L).1.length) (hn : (sidesOf c.a.L).1[i].coords.length ≤ 2 ^ 32)
    (hne : ∀ x ∈ (sidesOf c.a.L).1[i].coords, coordTag x ≠ 5) (hpc : st.pc = Host.addrOf (k + 5328)) :
    Eventually (step1 Host.exe) (fun st' ↦ AtBlk c F z Fs Cs pv s sp bytes σ' lines (i + 1) st'.data ∧ st'.pc = Host.addrOf (k + 5328)) st := by
  obtain ⟨p, hw, hall, hin⟩ := hE.coords (i := i) (by omega)
  refine (scan_head hE hS hp h (by omega) hall hpc).bind fun st1 ⟨h1, h2⟩ ↦ ?_
  refine (scan_run hE hS hp hw hn (fun j hj ↦ (hin j hj).1) (hall c.m0.dmem fun _ _ ↦ rfl).2.2.2 le_rfl (fun j hj _ ↦ hne _ (List.getElem_mem hj)) _ 0 (Nat.zero_add _) h1 h2).bind fun st ⟨h, hpc⟩ ↦ ?_
  generalize (sidesOf c.a.L).1[i].coords.length = n at h
  have hb := h.blk.pre.ctx.body
  let L := (sidesOf c.a.L).1.length
  let vs : List (BitVec 64) := [off (reg c.m0 .rsi) (40 * i), off (reg c.m0 .rsi) (40 * L), off (reg c.m0 .rsi) (40 * (i + 1)), z.1, BitVec.ofNat 64 s.point.length, BitVec.ofNat 64 (32 * n), BitVec.ofNat 64 (32 * n), p, BitVec.ofNat 64 n]
  have hrs : Share.atS0.regions (ghosts c.m0 2456 vs) = frameReg c.m0 2456 64 :: [] := rfl
  refine hb.go (A := Share.atS0) (vs := vs) hE hS hp Share.wS0 hrs trivial .nil hpc ⟨hb.call.rsp.trans (body_rsp 2456), h.blk.rbx, h.blk.rdx, h.rax, h.r14, h.r13, h.rcx, h.rsi, trivial⟩ ⟨⟨rfl, fwin h.blk.next rfl⟩, ⟨rfl, fwin h.blk.stop rfl⟩, trivial⟩
    trivial trivial trivial trivial ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' hl _ ↦ .done _ ⟨?_, hl.2.2⟩, fun st' hl _ ↦ ?_, fun st' hl _ ↦ ?_, trivial⟩
  · obtain ⟨g1, g2⟩ := h.blk.pre.walk (wb := []) (bs := []) (lim := []) hE hS hrs trivial .nil hl (by decide +kernel) (by decide +kernel) (fun p hp ↦ by cases hp) (fun b hb ↦ by cases hb) (fun b hb ↦ by cases hb) (by decide)
    exact ⟨g1, tmpl_reg (st := st) hl (v := .var 21) (by decide +kernel), tmpl_reg (st := st) hl (v := .var 22) (by decide +kernel), g2.fw h.blk.next (by decide) (by omega), g2.fw h.blk.stop (by decide) (by omega)⟩
  · have h3 : (CmpOp.apply .eq .W64 (off (reg c.m0 .rsi) (40 * (i + 1))) (off (reg c.m0 .rsi) (40 * L))) = true := (Bool.not_eq_false' _).mp hl.2.1.1
    exact absurd (of_decide_eq_true (cmp_eq64 h3).symm) (slot_ne (push_nw hE) hi)
  · have := of_decide_eq_false (cmp_eq64 hl.2.1.1).symm
    exact absurd rfl this

/-- **Stretch 12, first part** (directives 5321 to 5435): the search finds the bytecode's block. -/
theorem found_step (hE : AtEntry c) (hS : 2464 ≤ c.S) (hp : Placed balanceCode k) {fs : List (Array BusForm)} {cs : List ColumnClaim} (h : AtClaims c F z Fs Cs pv s fs cs sp bytes σ' lines st.data) (hpc : st.pc = Host.addrOf (k + 5321)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 5435) ∧ transcriptRun (busAt c.a.L c.a.colsA 2) c.a.ps.sponge = some (s, sp, bytes) ∧ ∃ p, BlockPlace c p ∧
      AtFound c F z Fs Cs pv s sp bytes σ' lines p st'.data) st := by
  have hw := h.walked
  rw [sidesAt_three] at hw
  obtain ⟨x, hx, he⟩ := run_ret hw
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  have hlen : 3 ≤ (sidesOf c.a.L).1.length := by simp [sidesOf, frameworkPush]
  have hpre : Pre c F z Fs Cs pv s sp bytes σ' lines [] st.data := ⟨⟨by simpa only [rest0, List.append_assoc, List.append_nil] using h.body, h.sent, h.words0, h.sides.wPtr, h.sides.cwPtr, h.point, h.claims, fun l hl ↦ ?_⟩, h.nPub, (h.sides.weights 0 (by decide)).2.2.1, (h.sides.weights 0 (by decide)).2.2.2⟩
  swap
  · have := h.forms l hl
    rw [ite_eq_left hl] at this
    obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    all_goals exact this
  have hb := hpre.ctx.body
  have hlt := h.wordsP.len
  have hblt := h.wordsP.bytes
  let L := (sidesOf c.a.L).1.length
  have hL : (BitVec.ofNat 64 L).toNat = L := BackWalks.ofNat_lt (BackWalks.word_lt hlt)
  have hB : (BitVec.ofNat 64 (40 * L)).toNat = 40 * L := BackWalks.ofNat_lt (BackWalks.word_lt hblt)
  have hpt := h.point.1
  let vs : List (BitVec 64) := [BitVec.ofNat 64 L, BitVec.ofNat 64 (40 * L), reg c.m0 .rsi, z.1, BitVec.ofNat 64 s.point.length]
  have hrs : atB.regions (ghosts c.m0 2456 vs) = frameReg c.m0 2456 64 :: [] := rfl
  refine hb.go (A := atB) (vs := vs) hE hS hp Share.wB hrs trivial .nil hpc ⟨hb.call.rsp.trans (body_rsp 2456), trivial⟩ ⟨⟨rfl, fwin hlt hL⟩, ⟨rfl, fwin hblt hB⟩, ⟨rfl, fwin h.wordsP.ptr rfl⟩, ⟨rfl, fwin (point_ptr h.point) rfl⟩, ⟨rfl, fwin (point_len h.point) (BackWalks.ofNat_lt (BackWalks.word_lt (point_len h.point)))⟩, trivial⟩
    trivial trivial trivial trivial ⟨trivial, trivial, trivial⟩ ⟨fun st' hl _ ↦ ?_, fun st' hl _ ↦ ?_, trivial⟩
  · have := of_decide_eq_true (BackWalks.eq_zero hl.2.1.1).symm
    have h2 : (BitVec.ofNat 64 L).toNat = 0 := this
    have h3 : 3 ≤ L := hlen
    omega
  obtain ⟨g1, g2⟩ := hpre.walk (wb := []) (bs := []) (lim := [(0, 736, 744)]) hE hS hrs trivial .nil hl (by decide +kernel) (by decide +kernel) (fun p hp ↦ .inl (by rw [List.mem_singleton.mp hp]; decide)) (fun b hb ↦ by cases hb) (fun b hb ↦ by cases hb) (by decide)
  have h0 : AtBlk c F z Fs Cs pv s sp bytes σ' lines 0 st'.data := ⟨g1, tmpl_reg (st := st) hl (v := .var 21) (by decide +kernel), tmpl_reg (st := st) hl (v := .var 22) (by decide +kernel), g2.fw (by rw [off, show BitVec.ofNat 64 (40 * 0) = 0#64 from rfl, BitVec.add_zero]; exact h.wordsP.ptr) (by decide) (by omega),
    fwout hrs hl (x := .bin .add .W64 (.var 20) (.var 19)) (by decide +kernel) (congrArg BitVec.toNat (add64 _ _))⟩
  refine (scan_skip hE hS hp h0 (by omega) (by simp [sidesOf, frameworkPush, Model.Bus.Balance.Block.full]) (by simp [sidesOf, frameworkPush, Model.Bus.Balance.Block.full, coordTag]) hl.2.2).bind fun st1 ⟨h1, p1⟩ ↦ ?_
  refine (scan_skip hE hS hp h1 (by omega) (by simp [sidesOf, frameworkPush, Model.Bus.Balance.Block.full]) (by simp [sidesOf, frameworkPush, Model.Bus.Balance.Block.full, coordTag]) p1).bind fun st2 ⟨h2, p2⟩ ↦ ?_
  have e2 : (sidesOf c.a.L).1[2]'(by omega) = theBlock c := by simp [sidesOf, frameworkPush, theBlock]
  have l2 : (theBlock c).coords.length = 16 := by simp [theBlock, Model.Bus.Balance.bytecodeBlock, Model.Bus.Balance.Block.full, busBits]
  obtain ⟨p, hnw, hall, hin⟩ := hE.coords (i := 2) (by omega)
  refine (scan_head hE hS hp h2 (by omega) hall p2).bind fun st3 ⟨h3, p3⟩ ↦ ?_
  simp only [e2] at hnw hall hin h3
  have hcs := (hall c.m0.dmem fun _ _ ↦ rfl).2.2.2
  refine (scan_run hE hS hp (e := 3) hnw (by omega) (fun j hj ↦ (hin j hj).1) hcs (by omega) (fun j hj h3 ↦ ?_) _ 0 (Nat.zero_add _) h3 p3).bind fun st4 ⟨h4, p4⟩ ↦ ?_
  · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    all_goals simp [theBlock, Model.Bus.Balance.bytecodeBlock, Model.Bus.Balance.Block.full, coordTag]
  have h3l : 3 < (theBlock c).coords.length := by omega
  have t3 : coordTag (theBlock c).coords[3] = 5 := by simp [theBlock, Model.Bus.Balance.bytecodeBlock, Model.Bus.Balance.Block.full, coordTag, busBits, List.range']
  refine (scan_one hE hS hp h4 h3l hnw (by omega) (v := 5) (by decide) (hin 3 h3l).1 (t3 ▸ coordTag_at (coords_get hcs h3l)) p4).mono fun st5 ⟨h5, p5⟩ ↦ ⟨p5, hx, p, ⟨l2 ▸ hnw, fun d hd ↦ ⟨(hall d hd).1, l2 ▸ (hall d hd).2.1, (hall d hd).2.2.1, (hall d hd).2.2.2⟩, hin⟩, h5.blk.pre, h5.rax, h5.blk.rbx, h5.blk.rdx, h5.r14, h5.r13.trans (by rw [l2])⟩

#guard_axioms found_step

end

end

end ProverAsm.Bus.X64.Balance.CutState
