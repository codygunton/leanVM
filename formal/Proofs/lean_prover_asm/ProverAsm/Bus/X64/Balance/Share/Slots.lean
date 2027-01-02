module

public import ProverAsm.Bus.X64.Balance.Share.MleCall
import all ProverAsm.Bus.X64.Balance.Share.Walks
import ProverAsm.Model.Bus.Balance.ShareEquiv
import ProverAsm.Bus.X64.Kit
import ProverAsm.Runtime.X64.RustAlloc
import ProverAsm.Heavy

/-!
# The bytecode's slots at `ζ` (directives 5448 to 5478)

- `slot_zero`, `slot_col`: slot `j` of the specification.
- `value_step`: slot `j`'s value is made at the frame's `272`: zero for a coordinate that is no column of the bytecode, `mle_eval_par`'s result for one that is. No bounds check fails.
- `store_leaf`: it is stored.
- `slots_loop`: the sixteen slots, to the return of `__rust_alloc` of the weights' copy.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Model.Bus.Balance ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open ProverAsm.Contract.Whir (CallKept)
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Statement.TranscriptTier (VecHdr LiveSwap)
open ProverAsm.Bus.X64.Balance.Share
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Prover
open LeanVM.Protocol.Verifier (busBits ColumnClaim)

set_option Elab.async false

public section

/-- The slots' number. -/
theorem slots_len (c : Call) (s : BusState) : (theSlots c s).toList.length = 16 := by simp [theSlots, bytecodeSlotsA, busBits]

section
variable [Kraken.Labels] {c : Call} {s : BusState} {j : Nat}

/-- The bytecode's first three columns are zero. -/
theorem bytecode_zero (hE : AtEntry c) : ∀ i < 3 * 2 ^ c.a.L.logBytecode, c.a.L.bytecode.getD i 0 = 0 := hE.call.pre.2.2.2.2.2.2.2.2.2.1

theorem slot_eq (hE : AtEntry c) : theSlots c s = shareSlots (theBlock c) (ProverAsm.Model.Bus.Balance.publicCols c.a.L.bytecode.toArray) (s.point.take c.a.L.logBytecode) :=
  (shareSlots_bytecodeBlock _ _ _ hE.call.inputs.len (bytecode_zero hE)).symm

/-- The first three slots are zero. -/
theorem slot_zero (hE : AtEntry c) (hj : j < 3) : (theSlots c s).toList[j]'(by rw [slots_len]; omega) = 0 := by
  simp only [slot_eq hE, shareSlots, Array.getElem_toList, Array.getElem_ofFn]
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  all_goals simp [theBlock, Model.Bus.Balance.bytecodeBlock, Model.Bus.Balance.Block.full]

omit [Kraken.Labels] in
/-- Coordinate `j` of the bytecode's block is its column `j`. -/
theorem coord_col (h3 : 3 ≤ j) (hj : j < 16) : ∃ h : j < (theBlock c).coords.length, (theBlock c).coords[j] = .publicCol j := by
  have hl : (theBlock c).coords.length = 16 := by simp [theBlock, Model.Bus.Balance.bytecodeBlock, Model.Bus.Balance.Block.full, busBits]
  refine ⟨by omega, ?_⟩
  simp only [theBlock, Model.Bus.Balance.bytecodeBlock, Model.Bus.Balance.Block.full]
  rw [List.getElem_append_right (by simpa using h3)]
  simp only [List.getElem_map, List.getElem_range', List.length_cons, List.length_nil]
  congr 1
  omega

/-- A later slot is the multilinear of its column. -/
theorem slot_col (hE : AtEntry c) (h3 : 3 ≤ j) (hj : j < 16) :
    (theSlots c s).toList[j]'(by rw [slots_len]; omega) = mleK (ProverAsm.Model.Bus.Balance.publicCols c.a.L.bytecode.toArray j) (s.point.take c.a.L.logBytecode) := by
  obtain ⟨h, e⟩ := coord_col (c := c) h3 hj
  simp only [slot_eq hE, shareSlots, Array.getElem_toList, Array.getElem_ofFn, List.getElem?_eq_getElem h, e]

/-- **The column's entry in `public`**: its address and its length. -/
theorem pub_entry (hE : AtEntry c) {F : Fix} {m : MachineData} (h : Words0 c F m) (hj : j < 16) : UsizeAt m.dmem (off F.pub (16 * j)) (colPtr c j).toNat ∧ UsizeAt m.dmem (off F.pub (16 * j + 8)) (2 ^ c.a.L.logBytecode) := by
  obtain ⟨-, -, hall⟩ := h.pubAt
  have hl : j < (pubCols c.a).length := by simpa [pubCols, ProverAsm.Model.Bus.Leaves.publicCols, busBits] using hj
  obtain ⟨h1, h2, -⟩ := hall j hl
  have e1 : (pubBufs c).getD j 0 = colPtr c j := by
    have : j < 2 ^ busBits := hj
    simp [pubBufs, List.getD_eq_getElem?_getD, this, colPtr]
  have e2 : (pubCols c.a)[j].length = 2 ^ c.a.L.logBytecode := by
    have hq : c.a.L.bytecode.toArray.size >>> busBits = c.a.L.bytecode.toArray.size / 2 ^ busBits := Nat.shiftRight_eq_div_pow _ _
    rw [← (hE.col_len hj).1]
    simp only [pubCols, ProverAsm.Model.Bus.Leaves.publicCols, List.getElem_map, Array.getElem_toList, Array.getElem_ofFn, colOf, ProverAsm.Model.Bus.Balance.publicCols, hq, Nat.add_mul, Nat.one_mul]
  rw [e1] at h1
  rw [e2] at h2
  exact ⟨h1, h2⟩

omit [Kraken.Labels] in
theorem entry_word {d : DataMem} {a : BitVec 64} {o v : Nat} (h : WordAt d (off a (o + 8)) 8 v) : WordAt d (off a o + BitVec.ofNat 64 8) 8 v := by
  rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add]

omit [Kraken.Labels] in
/-- The entry's address, as the code makes it. -/
theorem entry_alias (a : BitVec 64) (hj : j < 16) : BinOp.apply .add .W64 a (BinOp.apply .shl .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 4)) = off a (16 * j) + BitVec.ofInt 64 0 := by
  have e : BinOp.apply .shl .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * j) := by
    interval_cases j <;> decide
  rw [add64, e, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, off]

omit [Kraken.Labels] in
/-- Three zero words are the zero scalar. -/
theorem zero_bytes {d : DataMem} {a : BitVec 64} (hnw : NoWrap a 24) (h : ∀ m < 3, WordAt d (a + BitVec.ofNat 64 (8 * m)) 8 0) : BytesAt d a (E.toBytes 0) := bytesOfWords hnw fun m hm ↦ by
  have e : (lwk m (0 : E)).toNat = 0 := by
    obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    all_goals decide +kernel
  rw [e]
  exact h m hm

omit [Kraken.Labels] in
/-- Words of a scalar in the frame. -/
theorem words_of_bytes {d : DataMem} {a : BitVec 64} {x : E} (hnw : NoWrap a 24) (h : BytesAt d a x.toBytes) {m : Nat} (hm : m < 3) : WordAt d (a + BitVec.ofNat 64 (8 * m)) 8 (lwk m x).toNat := by
  have h1 : EsAt d a (#[x] : Array E).toList := ⟨hnw, by rw [ProverAsm.Bus.X64.LayoutTables.flatMap_one]; exact h⟩
  have := es_word h1 (i := 0) (by simp) hm
  rwa [Nat.mul_zero, Nat.zero_add] at this

/-- A region of the inputs is apart from a part of a held block. -/
theorem inputs_own (hE : AtEntry c) {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {δ n : Nat} {m : MachineData} {b : BitVec 64} (hb : Body c σ' lines own δ m) (hn : 0 < n) (hw : NoWrap b n) (hi : ∀ q, InRange b n q → c.a.inputs q)
    {x : BitVec 64 × Nat} (hx : x ∈ own) : ∀ q, InRange b n q → ¬ InRange x.1 x.2 q := fun q hq hq' ↦ by
  obtain ⟨R, -⟩ := hE.inputRo hn hw hi
  obtain ⟨f1, f2, -, -⟩ := R.free q ⟨_, List.mem_singleton_self _, hq⟩
  rcases hb.call.own_src hx hq' with (hx | hx | ⟨j, hj, hx⟩) | ⟨r, hr, hx⟩
  · exact f1 hx
  · exact not_none_of_some (hE.call.inputs.apart q (hi q hq)).2.2.2 hx
  · exact f2 (inRegions_app.mpr (.inl (line_region hj hx)))
  · exact f2 (inRegions_app.mpr (.inr ⟨r, List.mem_cons_of_mem _ hr, hx⟩))

end

section
variable [Host] {k S0 Sw j : Nat} {offS : Nat} {c : Call} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {s0 st : MachineState} {F : Fix} {z : BitVec 64 × Nat} {Fs : Nat → FormBufs} {Cs : ClaimBufs} {pv : VecHdr} {s : BusState} {sp : Sponge}
  {bytes : List UInt8} {sb p : BitVec 64}

theorem bf_nw (hE : AtEntry c) (hS : 2464 ≤ c.S) : NoWrap (bf c.m0 272) 24 := by
  have h1 := hE.args.wrap
  have h2 := hE.home.rsp
  have h3 := bf_nat hE (by omega) (o := 272) (by decide)
  unfold NoWrap
  omega

/-- **Slot `j`'s value** (directives 5448 to 5469). -/
theorem value_step (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hS : busStack S0 ≤ c.S) (hbud : c.rt.budget = S0) (ho : c.sc.off = offS) (hE : AtEntry c) (hp : Placed balanceCode k) (hP : BlockPlace c p) (hk1 : c.a.L.logBytecode ≤ s.point.length)
    (hk2 : 0 < s.point.length) (h : AtSlot c F z Fs Cs pv s sp bytes σ' lines sb p j st.data) (hj : j < 16) (hpc : st.pc = Host.addrOf (k + 5448)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 5469) ∧ ∃ σ'' lines'', AtSlot c F z Fs Cs pv s sp bytes σ'' lines'' sb p j st'.data ∧
      BytesAt st'.data.dmem (bf c.m0 272) ((theSlots c s).toList[j]'(by rw [slots_len]; exact hj)).toBytes) ∨ BalanceRefused k s0 st') st := by
  have hS1 : S0 + 73728 ≤ c.S := hS
  have hS2 : 2464 ≤ c.S := by omega
  have hb := h.pre.ctx.body
  have hl16 : (theBlock c).coords.length = 16 := by simp [theBlock, Model.Bus.Balance.bytecodeBlock, Model.Bus.Balance.Block.full, busBits]
  have hjl : j < (theBlock c).coords.length := by omega
  have hpw : p.toNat + 32 * 16 ≤ 2 ^ 64 := hP.wrap
  have jn : (BitVec.ofNat 64 j).toNat = j := BackWalks.ofNat_lt (by omega)
  have sn : (BitVec.ofNat 64 16).toNat = 16 := rfl
  have cnat : (off p (32 * j)).toNat = p.toNat + 32 * j := toNat_add_ofNat _ _ (by omega)
  have r14 : reg st.data .r14 = off p (32 * j) + BitVec.ofInt 64 8 := h.r14
  let cb : BitVec 64 := off p (32 * j)
  let κ : BitVec 64 := BitVec.ofNat 64 c.a.L.logBytecode
  let jb : BitVec 64 := BitVec.ofNat 64 j
  let sixteen : BitVec 64 := BitVec.ofNat 64 16
  let rb : BitVec 64 := off sb (24 * j)
  have cnat : cb.toNat = p.toNat + 32 * j := cnat
  have lt16 : ∀ b, CmpOp.apply .ult .W64 jb sixteen = b → b = true := fun b hb ↦ by
    rw [cmp_ult64 hb]
    exact decide_eq_true (show jb.toNat < sixteen.toNat by rw [show jb.toNat = j from jn]; exact hj)
  have hX : (sb, 384) ∈ [(sb, 384)] := List.mem_singleton_self _
  have hsl : ∀ {d d' : DataMem}, OwnSame [(sb, 384)] d d' → EsAt d sb ((theSlots c s).toList.take j) → EsAt d' sb ((theSlots c s).toList.take j) := fun ho h ↦
    (Eqs.ofOwn ho (.inr ⟨_, hX, rfl, by rw [List.length_take, slots_len]; show 24 * _ ≤ 384; omega⟩)).es h
  by_cases h3 : j < 3
  · -- A coordinate that is no column.
    have tg : ∃ v, v < 7 ∧ v ≠ 5 ∧ UsizeAt c.m0.dmem cb v := ⟨_, coordTag_lt _, by
      obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      all_goals simp [theBlock, Model.Bus.Balance.bytecodeBlock, Model.Bus.Balance.Block.full, coordTag], coordTag_at (coords_get (hP.words c.m0.dmem fun _ _ ↦ rfl).2.2.2 hjl)⟩
    obtain ⟨v, v7, v5, hv⟩ := tg
    have hin := (hP.inp j hjl).1
    have hnw : NoWrap cb 8 := by
      unfold NoWrap
      omega
    have vv : (BitVec.ofNat 64 v).toNat = v := BackWalks.ofNat_lt (by omega)
    have hw := input_word hE hb hin hv
    rw [← vv] at hw
    let tv : BitVec 64 := BitVec.ofNat 64 v
    let vs : List (BitVec 64) := [cb, 0, 0, z.1, 0, 0, 0, 0, sixteen, κ, tv, jb, rb]
    have hrs : Share.atZ.regions (ghosts c.m0 2456 vs) = frameReg c.m0 2456 64 :: [(cb, 8)] := rfl
    have hra : AllOf (Seen c.S c.m0 64 st.data.dmem) [(cb, 8)] := ⟨inputSeen hE hb (by decide) hnw hin, trivial⟩
    refine hb.go (A := Share.atZ) (vs := vs) hE hS2 hp Share.wZ hrs hra (List.pairwise_singleton _ _) hpc ⟨hb.call.rsp.trans (body_rsp 2456), h.rbx, h.r15, h.r13, h.r12, r14, h.rbp, trivial⟩
      ⟨⟨rfl, by rw [BitVec.add_zero]; exact hw⟩, trivial⟩ trivial trivial ⟨hE.slotAt hS2 (o := 272) (by decide) (by decide), trivial⟩ trivial ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' hl _ ↦ ?_, fun st' hl _ ↦ ?_, fun st' hl _ ↦ ?_, trivial⟩
    · exact absurd (lt16 _ ((Bool.not_eq_true' _).mp hl.2.1.1)) (by decide)
    · obtain ⟨q1, q2⟩ := h.pre.walk (wb := []) (bs := [(sb, 384)]) (lim := [(0, 280, 304)]) hE hS2 hrs hra (List.pairwise_singleton _ _) hl (by decide +kernel) (by decide +kernel) (fun p hp ↦ .inl (by rw [List.mem_singleton.mp hp]; decide)) (fun b hb ↦ by cases hb)
        (fun b hb ↦ ⟨hb, List.not_mem_nil⟩) (by decide)
      refine .done _ (.inl ⟨hl.2.2, σ', lines, ⟨q1, tmpl_reg (st := st) hl (v := .var 21) (by decide +kernel), tmpl_reg (st := st) hl (v := .var 27) (by decide +kernel), tmpl_reg (st := st) hl (v := .var 26) (by decide +kernel), tmpl_reg (st := st) hl (v := .var 29) (by decide +kernel),
        tmpl_reg (st := st) hl (v := .ptr 1 8) (by decide +kernel), tmpl_reg (st := st) hl (v := .var 30) (by decide +kernel), q2.fw h.buf (by decide) (by omega), hsl q2.own h.slots⟩, ?_⟩)
      rw [slot_zero hE h3]
      have f0 : FW c st'.data 272 0 := fwout hrs hl (x := .lit 0) (by decide +kernel) rfl
      have f1 : FW c st'.data 280 0 := fwout hrs hl (x := .lit 0) (by decide +kernel) rfl
      have f2 : FW c st'.data 288 0 := fwout hrs hl (x := .lit 0) (by decide +kernel) rfl
      refine zero_bytes (bf_nw hE hS2) fun m hm ↦ ?_
      have e : bf c.m0 272 + BitVec.ofNat 64 (8 * m) = bf c.m0 (272 + 8 * m) := bf_off _ _ _
      rw [e]
      obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      exacts [f0, f1, f2]
    · have h5 := (tag_five v7).symm.trans ((Bool.not_eq_false' _).mp hl.2.1.1)
      exact absurd (of_decide_eq_true h5) v5
  · -- A column of the bytecode.
    have h3 : 3 ≤ j := by omega
    obtain ⟨_, hco⟩ := coord_col (c := c) h3 hj
    have hin := (hP.inp j hjl).2 j hco
    have hnw : NoWrap cb 16 := by
      unfold NoWrap
      omega
    have hir : ∀ q, InRange cb 16 q → c.a.inputs q := fun q hq ↦ by
      obtain ⟨t, ht, rfl⟩ := exists_off hq
      exact hin t ht
    have hcw := coords_get (hP.words st.data.dmem fun q hq ↦ hb.inputs hE hq).2.2.2 hjl
    rw [hco] at hcw
    simp only [ProverAsm.Contract.Bus.Balance.CoordAt] at hcw
    have w1 := wordAt_of_usizeAt hcw.1
    have w2 : WordAt st.data.dmem (cb + BitVec.ofNat 64 8) 8 jb.toNat := by
      rw [show jb.toNat = j from jn]
      exact wordAt_of_usizeAt hcw.2
    -- The column's entry.
    have hpub : (F.pub, 256) ∈ psBlocks c pv ++ (rest0 c F z Fs Cs s ++ [(sb, 384)]) := by
      simp only [rest0, Fix.blocks, Fix.blocks0, List.mem_append, List.mem_cons]
      tauto
    obtain ⟨u1, u2⟩ := pub_entry hE h.pre.ctx.words0 hj
    have hcl : (BitVec.ofNat 64 (2 ^ c.a.L.logBytecode)).toNat = 2 ^ c.a.L.logBytecode := BackWalks.ofNat_lt (Nat.pow_lt_pow_right (by decide) (by have := hE.kappa_lt; omega))
    have w3 := wordAt_of_usizeAt u1
    have w4 := wordAt_of_usizeAt u2
    rw [← hcl] at w4
    let pe : BitVec 64 := off F.pub (16 * j)
    let cl : BitVec 64 := BitVec.ofNat 64 (2 ^ c.a.L.logBytecode)
    have hs1 : Seen c.S c.m0 64 st.data.dmem (cb, 16) := inputSeen hE hb (by decide) hnw hin
    have hs2 : Seen c.S c.m0 64 st.data.dmem (pe, 16) := (own_seen hE.home hE.args hb.call hpub le_rfl (show 0 < 256 by decide)).part (o := 16 * j) (k := 16) (by show _ ≤ 256; omega) (by decide)
    have hpnw : NoWrap F.pub 256 := (own_live hb.call hpub).2.1
    let vs : List (BitVec 64) := [cb, pe, 0, z.1, 0, 0, 0, 0, sixteen, κ, 0, jb, rb, jb, colPtr c j, cl, F.pub, sixteen]
    have hrs : Share.atQ.regions (ghosts c.m0 2456 vs) = frameReg c.m0 2456 64 :: [(cb, 16), (pe, 16)] := rfl
    have hra : AllOf (Seen c.S c.m0 64 st.data.dmem) [(cb, 16), (pe, 16)] := ⟨hs1, hs2, trivial⟩
    have hpw : ([(cb, 16), (pe, 16)] : List (BitVec 64 × Nat)).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := List.pairwise_cons.mpr ⟨fun r hr ↦ by
      rw [List.mem_singleton.mp hr]
      exact seen_apart hs1 hs2 fun q hq hq' ↦ inputs_own hE hb (by decide) hnw hir hpub q hq (part_in hpnw (o := 16 * j) (w := 16) (by omega) hq'), List.pairwise_singleton _ _⟩
    refine hb.go (A := Share.atQ) (vs := vs) hE hS2 hp Share.wQ hrs hra hpw hpc ⟨hb.call.rsp.trans (body_rsp 2456), h.rbx, h.r15, h.r13, h.r12, r14, h.rbp, trivial⟩
      ⟨⟨rfl, by rw [BitVec.add_zero]; exact w1⟩, ⟨rfl, w2⟩, ⟨rfl, by rw [BitVec.add_zero]; exact w3⟩, ⟨rfl, entry_word w4⟩, ⟨rfl, fwin h.pre.ctx.words0.pub rfl⟩, ⟨rfl, fwin h.pre.nPub rfl⟩, trivial⟩ ⟨entry_alias F.pub hj, trivial⟩ trivial trivial trivial ⟨trivial, trivial, rfl, trivial⟩
      ⟨fun st' hl _ ↦ ?_, fun st' hl _ ↦ ?_, fun st1 hl hrl ↦ ?_, trivial⟩
    · exact absurd (lt16 _ ((Bool.not_eq_true' _).mp hl.2.1.1)) (by decide)
    · exact absurd (lt16 _ ((Bool.not_eq_true' _).mp hl.2.1.1)) (by decide)
    obtain ⟨g1, g2, g3⟩ := h.pre.ctx.leaf (wb := []) (bs := [(sb, 384)]) (o := 0) (δ' := 8) (lim := [(0, 0, 8)]) hE hS2 hrs hra hpw hl (by decide +kernel) rfl (by decide +kernel) (fun p hp ↦ .inl (by rw [List.mem_singleton.mp hp]; decide)) (fun b hb ↦ by cases hb)
      fun b hb ↦ ⟨hb, List.not_mem_nil⟩
    have rdi : reg st1.data .rdi = bf c.m0 272 := (tmpl_reg (st := st) hl (v := .ptr 0 280) (by decide +kernel)).trans (frame_slot (F := 2456) (n := 64) 272)
    refine (h.pre.mle (L := frOf [(0, 0, 8)]) hB hS hbud ho hE g1 g2 g3 (by decide) hj hk1 hk2 hl.2.2.1 hl.2.2.2 rdi (tmpl_reg (st := st) hl (v := .var 32) (by decide +kernel)) ((congrArg BitVec.toNat (tmpl_reg (st := st) hl (v := .var 33) (by decide +kernel))).trans hcl)
      (tmpl_reg (st := st) hl (v := .var 21) (by decide +kernel)) ((congrArg BitVec.toNat (tmpl_reg (st := st) hl (v := .var 27) (by decide +kernel))).trans (BackWalks.ofNat_lt (by have := hE.kappa_lt; omega))) (hr.trans hrl)).bind fun st2 h2 ↦ h2.elim (fun ⟨e1, e2, _, e4, e5, σ2, l2, e6⟩ ↦ ?_) fun h2 ↦ .done _ (.inr h2)
    have rg : ∀ {r : Reg64} {x : Sym}, calleeSaved r = true → Share.wQ.S2.reg r = some x → reg st2.data r = x.eval (Share.atQ.envAt k (ghosts c.m0 2456 vs) st.data) := fun h1 h2 ↦ (e4 _ h1).trans (tmpl_reg (st := st) hl h2)
    let vs2 : List (BitVec 64) := [0, 0, 0, z.1, 0, 0, 0, 0, sixteen, κ, off p (32 * j) + BitVec.ofNat 64 8, jb, rb]
    have hrs2 : Share.atR.regions (ghosts c.m0 2456 vs2) = frameReg c.m0 2456 64 :: [] := rfl
    refine e6.ctx.body.go (A := Share.atR) (vs := vs2) hE hS2 hp Share.wR hrs2 trivial .nil e1 ⟨e6.ctx.body.call.rsp.trans (body_rsp 2456), rg (r := .rbx) (x := .var 21) rfl (by decide +kernel), rg (r := .r15) (x := .var 27) rfl (by decide +kernel),
      rg (r := .r13) (x := .var 26) rfl (by decide +kernel), rg (r := .r12) (x := .var 29) rfl (by decide +kernel), rg (r := .r14) (x := .ptr 1 8) rfl (by decide +kernel), rg (r := .rbp) (x := .var 30) rfl (by decide +kernel), trivial⟩
      trivial trivial trivial trivial trivial ⟨trivial, trivial⟩ ⟨fun st3 hl3 _ ↦ ?_, trivial⟩
    obtain ⟨q1, q2⟩ := e6.walk (wb := []) (bs := [(sb, 384)]) (lim := []) hE hS2 hrs2 trivial .nil hl3 (by decide +kernel) (by decide +kernel) (fun p hp ↦ by cases hp) (fun b hb ↦ by cases hb) (fun b hb ↦ ⟨hb, List.not_mem_nil⟩) (by decide)
    refine .done _ (.inl ⟨hl3.2.2, σ2, l2, ⟨q1, tmpl_reg (st := st2) hl3 (v := .var 21) (by decide +kernel), tmpl_reg (st := st2) hl3 (v := .var 27) (by decide +kernel), tmpl_reg (st := st2) hl3 (v := .var 26) (by decide +kernel),
      tmpl_reg (st := st2) hl3 (v := .var 29) (by decide +kernel), tmpl_reg (st := st2) hl3 (v := .var 28) (by decide +kernel), tmpl_reg (st := st2) hl3 (v := .var 30) (by decide +kernel), q2.fw (e2.fw h.buf (by decide) (by omega)) (by decide) (by omega),
      hsl q2.own (hsl e2.own h.slots)⟩, ?_⟩)
    rw [slot_col hE h3 hj]
    exact (q2.eqs (o := 272) (n := 24) (by decide) (by decide)).bytes (by rw [NativeProver.Transcript.length_toBytes]) e5

#guard_axioms value_step

/-- The registers of a slot's store. -/
def valVs (c : Call) (z : BitVec 64 × Nat) (sb p : BitVec 64) (j : Nat) (x : E) : List (BitVec 64) :=
  [off sb (24 * j), 0, 0, z.1, 0, 0, 0, 0, BitVec.ofNat 64 16, BitVec.ofNat 64 c.a.L.logBytecode, off p (32 * j) + BitVec.ofNat 64 8, BitVec.ofNat 64 j, 0, lwk 0 x, lwk 1 x, lwk 2 x]

/-- **Slot `j`'s store at a leaf of its walk**: one more slot is in the buffer, and all else stays. -/
theorem store_leaf {st' : MachineState} {lf : Leaf} {o δ' : Nat} {x : E} (hE : AtEntry c) (hS : 2464 ≤ c.S) (h : AtSlot c F z Fs Cs pv s sp bytes σ' lines sb p j st.data) (hj : j < 16) (hx : (theSlots c s).toList[j]'(by rw [slots_len]; exact hj) = x)
    (hl : lf.Holds (Share.atV.envAt k (ghosts c.m0 2456 (valVs c z sb p j x)) st.data) k st') (hsp : lf.S.reg .rsp = some (.ptr 0 (o : Int))) (ho : o + δ' = 8) (hw : writesWithin lf.S [(0, 0, 8), (1, 0, 24)] = true)
    (hws : (hasWord Share.atV lf.S 1 0 (.var 31) && hasWord Share.atV lf.S 1 8 (.var 32) && hasWord Share.atV lf.S 1 16 (.var 33)) = true) :
    Body c σ' lines (psBlocks c pv ++ (rest0 c F z Fs Cs s ++ [(sb, 384)])) δ' st'.data ∧ Sent c pv sp bytes σ' st'.data ∧ Stay c (frOf [(0, 0, 8), (1, 0, 24)]) (psBlocks c pv ++ rest0 c F z Fs Cs s) st.data st'.data ∧
      EsAt st'.data.dmem sb ((theSlots c s).toList.take (j + 1)) := by
  have hb := h.pre.ctx.body
  have hX : (sb, 384) ∈ [(sb, 384)] := List.mem_singleton_self _
  have hso : (sb, 384) ∈ psBlocks c pv ++ (rest0 c F z Fs Cs s ++ [(sb, 384)]) := List.mem_append_right _ (List.mem_append_right _ hX)
  have hnw : NoWrap sb 384 := (own_live hb.call hso).2.1
  have hnw' : sb.toNat + 384 ≤ 2 ^ 64 := hnw
  have hsn : Seen c.S c.m0 64 st.data.dmem (off sb (24 * j), 24) := (own_seen hE.home hE.args hb.call hso le_rfl (show 0 < 384 by decide)).part (o := 24 * j) (k := 24) (by show _ ≤ 384; omega) (by decide)
  have hrs : Share.atV.regions (ghosts c.m0 2456 (valVs c z sb p j x)) = frameReg c.m0 2456 64 :: [(off sb (24 * j), 24)] := rfl
  have hpart : ∀ q, InRange (off sb (24 * j)) 24 q → InRange sb 384 q := fun q hq ↦ part_in hnw (o := 24 * j) (w := 24) (by omega) hq
  obtain ⟨g1, g2, g3⟩ := h.pre.ctx.leaf (wb := [(sb, 384)]) (bs := []) hE hS hrs ⟨hsn, trivial⟩ (List.pairwise_singleton _ _) hl hsp ho hw (fun p hp ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact .inl ⟨rfl, by decide⟩
    · refine .inr ⟨by decide, fun b n hbn ↦ ?_⟩
      rw [hrs] at hbn
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbn)
      exact ⟨le_rfl, fun q hq ↦ ⟨_, hX, hpart q hq⟩⟩) (fun b hb ↦ hb) fun b hb ↦ by cases hb
  refine ⟨g1, g2, by simpa only [List.append_nil] using g3, ?_⟩
  -- The slots before it.
  obtain ⟨-, -, same⟩ := tmpl_leaf (F := 2456) (n := 64) hE.home hE.args hb.call (by decide) hS hrs (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact hsn) (List.pairwise_singleton _ _) hl (o := o) (f' := 2456 + δ') hsp (by omega) hw (fun p hp ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact .inl ⟨rfl, by decide⟩
    · refine .inr ⟨by decide, fun b n hbn ↦ ?_⟩
      rw [hrs] at hbn
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbn)
      exact ⟨le_rfl, fun q hq ↦ .inr ⟨_, hso, hpart q hq⟩⟩)
  have hn : ((theSlots c s).toList.take j).length = j := by rw [List.length_take, slots_len]; omega
  have hsb : (off sb (24 * j)).toNat = sb.toNat + 24 * j := toNat_add_ofNat _ _ (by omega)
  have old : EsAt st'.data.dmem sb ((theSlots c s).toList.take j) := by
    refine ⟨h.slots.1, fun i hi ↦ Eq.trans ?_ (h.slots.2 i hi)⟩
    have hi' : i < 24 * j := by rwa [ProverAsm.Bus.X64.LayoutTables.esBytes_length, hn] at hi
    have e : (sb + BitVec.ofNat 64 i).toNat = sb.toNat + i := toNat_add_ofNat _ _ (by omega)
    have hin : InRange sb 384 (sb + BitVec.ofNat 64 i) := inRange_lt' (by omega)
    refine same _ (fun hx ↦ hb.call.own_stk hE.home hso hin hx) fun p hp h0 b n hbn ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact absurd rfl h0
    · rw [hrs] at hbn
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbn)
      rw [hsb, e]
      omega
  have h1 : (Share.atV.regions (ghosts c.m0 2456 (valVs c z sb p j x)))[1]? = some (off sb (24 * j), 24) := rfl
  simp only [Bool.and_eq_true] at hws
  have new : BytesAt st'.data.dmem (off sb (24 * j)) x.toBytes := bytesOfWords hsn.noWrap fun m hm ↦ by
    obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    · exact leaf_word hl.1 hws.1.1 h1
    · exact leaf_word hl.1 hws.1.2 h1
    · exact leaf_word hl.1 hws.2 h1
  rw [List.take_succ_eq_append_getElem (by rw [slots_len]; exact hj), hx]
  refine ProverAsm.Bus.X64.BalanceCallees.FoldHalves.esAt_snoc old ⟨?_, ?_⟩ (by rw [hn]; unfold NoWrap; omega)
  · rw [hn]
    exact hsn.noWrap
  · rw [hn, ProverAsm.Bus.X64.LayoutTables.flatMap_one]
    exact new

/-- **Slot `j` is stored** (directives 5469 to 5478), and it is not the last. -/
theorem slot_step (hS : busStack S0 ≤ c.S) (hE : AtEntry c) (hp : Placed balanceCode k) (h : AtSlot c F z Fs Cs pv s sp bytes σ' lines sb p j st.data) (hj : j < 16) {x : E} (hx : (theSlots c s).toList[j]'(by rw [slots_len]; exact hj) = x)
    (hv : BytesAt st.data.dmem (bf c.m0 272) x.toBytes) (hpc : st.pc = Host.addrOf (k + 5469)) {R : MachineState → Prop} (next : j + 1 < 16 → ∀ st', st'.pc = Host.addrOf (k + 5448) → AtSlot c F z Fs Cs pv s sp bytes σ' lines sb p (j + 1) st'.data → Reaches st st' →
      Eventually (step1 Host.exe) R st')
    (last : j + 1 = 16 → ∀ st', st'.pc = Kraken.label! rustAllocLabel → retOf st'.data = Host.addrOf (k + 5482) → (reg st'.data .rdi).toNat = 384 → (reg st'.data .rsi).toNat = 8 →
      Body c σ' lines (psBlocks c pv ++ (rest0 c F z Fs Cs s ++ [(sb, 384)])) 8 st'.data → Sent c pv sp bytes σ' st'.data → Stay c (frOf [(0, 0, 8), (1, 0, 24)]) (psBlocks c pv ++ rest0 c F z Fs Cs s) st.data st'.data → EsAt st'.data.dmem sb (theSlots c s).toList →
      Reaches st st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hS1 : S0 + 73728 ≤ c.S := hS
  have hS2 : 2464 ≤ c.S := by omega
  have hb := h.pre.ctx.body
  have hso : (sb, 384) ∈ psBlocks c pv ++ (rest0 c F z Fs Cs s ++ [(sb, 384)]) := List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _))
  have hsn : Seen c.S c.m0 64 st.data.dmem (off sb (24 * j), 24) := (own_seen hE.home hE.args hb.call hso le_rfl (show 0 < 384 by decide)).part (o := 24 * j) (k := 24) (by show _ ≤ 384; omega) (by decide)
  have hrs : Share.atV.regions (ghosts c.m0 2456 (valVs c z sb p j x)) = frameReg c.m0 2456 64 :: [(off sb (24 * j), 24)] := rfl
  have fv : ∀ m < 3, FW c st.data (272 + 8 * m) (lwk m x).toNat := fun m hm ↦ by
    have := words_of_bytes (bf_nw hE hS2) hv hm
    rwa [show bf c.m0 272 + BitVec.ofNat 64 (8 * m) = bf c.m0 (272 + 8 * m) from bf_off _ _ _] at this
  have rbp : reg st.data .rbp = off sb (24 * j) + BitVec.ofInt 64 0 := by rw [h.rbp, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hs1 : BinOp.apply .add .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (j + 1) := by rw [add64, ← BitVec.ofNat_add]
  have hend : ∀ b, CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 16) = b → b = decide (j + 1 = 16) := fun b hb ↦ by
    rw [hs1] at hb
    rw [cmp_eq64 hb]
    exact decide_eq_decide.mpr ⟨fun h ↦ ofNat_inj64 (by omega) (by decide) h, fun h ↦ by rw [h]⟩
  refine hb.go (A := Share.atV) (vs := valVs c z sb p j x) hE hS2 hp Share.wV hrs ⟨hsn, trivial⟩ (List.pairwise_singleton _ _) hpc ⟨hb.call.rsp.trans (body_rsp 2456), h.rbx, h.r15, h.r13, h.r12, h.r14, rbp, trivial⟩
    ⟨⟨rfl, fwin (fv 0 (by decide)) rfl⟩, ⟨rfl, fwin (fv 1 (by decide)) rfl⟩, ⟨rfl, fwin (fv 2 (by decide)) rfl⟩, trivial⟩ trivial trivial ⟨hE.slotAt hS2 (o := 272) (by decide) (by decide), trivial⟩ trivial ⟨trivial, rfl, trivial⟩ ⟨fun st' hl hr ↦ ?_, fun st' hl hr ↦ ?_, trivial⟩
  · have hne := of_decide_eq_false (hend _ ((Bool.not_eq_true' _).mp hl.2.1.1)).symm
    obtain ⟨g1, g2, g3, g4⟩ := store_leaf (o := 8) (δ' := 0) hE hS2 h hj hx hl (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
    refine next (by omega) st' hl.2.2 ⟨h.pre.keep hE g1 g2 (g3.sub fun b hb ↦ List.mem_append_right _ hb) (by decide), tmpl_reg (st := st) hl (v := .var 21) (by decide +kernel), tmpl_reg (st := st) hl (v := .var 27) (by decide +kernel), tmpl_reg (st := st) hl (v := .var 26) (by decide +kernel),
      (tmpl_reg (st := st) hl (v := .bin .add .W64 (.var 29) (.lit 1)) (by decide +kernel)).trans hs1, (tmpl_reg (st := st) hl (v := .bin .add .W64 (.lit 32) (.var 28)) (by decide +kernel)).trans ?_, (tmpl_reg (st := st) hl (v := .ptr 1 24) (by decide +kernel)).trans ?_, g3.fw h.buf (by decide) (by omega), g4⟩ hr
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (off p (32 * j) + BitVec.ofNat 64 8) = off p (32 * (j + 1)) + BitVec.ofNat 64 8
      rw [add64, off, off, Nat.mul_add, BitVec.ofNat_add, Nat.mul_one]
      generalize BitVec.ofNat 64 (32 * j) = y
      bv_omega
    · show off sb (24 * j) + BitVec.ofInt 64 24 = off sb (24 * (j + 1))
      rw [off, off, Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc]
      rfl
  · have he := of_decide_eq_true (hend _ ((Bool.not_eq_false' _).mp hl.2.1.1)).symm
    obtain ⟨g1, g2, g3, g4⟩ := store_leaf (o := 0) (δ' := 8) hE hS2 h hj hx hl (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
    rw [he, List.take_of_length_le (by rw [slots_len])] at g4
    exact last he st' hl.2.2.1 hl.2.2.2 (congrArg BitVec.toNat (tmpl_reg (st := st) hl (v := .lit 384) (by decide +kernel))) (congrArg BitVec.toNat (tmpl_reg (st := st) hl (v := .lit 8) (by decide +kernel))) g1 g2 g3 g4 hr

/-- **The weights' copy has its buffer `wb`** (directive 5482), and the sixteen slots are in `sb`. -/
structure AtCopy (c : Call) (F : Fix) (z : BitVec 64 × Nat) (Fs : Nat → FormBufs) (Cs : ClaimBufs) (pv : VecHdr) (s : BusState) (sp : Sponge) (bytes : List UInt8) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (sb wb : BitVec 64) (m : MachineData) : Prop where
  pre : Pre c F z Fs Cs pv s sp bytes σ' lines [(sb, 384), (wb, 384)] m
  rax : reg m .rax = wb
  ne : wb ≠ 0
  buf : FW c m 56 sb.toNat
  slots : EsAt m.dmem sb (theSlots c s).toList

/-- **The weights' copy is allocated** (the call at 5481): a new block, or a refused allocation. -/
theorem last_alloc (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hS : busStack S0 ≤ c.S) (hE : AtEntry c) (hp : Placed balanceCode k) {j : Nat} {m : MachineData} (h : AtSlot c F z Fs Cs pv s sp bytes σ' lines sb p j m)
    (g1 : Body c σ' lines (psBlocks c pv ++ (rest0 c F z Fs Cs s ++ [(sb, 384)])) 8 st.data) (g2 : Sent c pv sp bytes σ' st.data) (g3 : Stay c (frOf [(0, 0, 8), (1, 0, 24)]) (psBlocks c pv ++ rest0 c F z Fs Cs s) m st.data) (g4 : EsAt st.data.dmem sb (theSlots c s).toList)
    (hpc : st.pc = Kraken.label! rustAllocLabel) (hret : retOf st.data = Host.addrOf (k + 5482)) (rdi : (reg st.data .rdi).toNat = 384) (rsi : (reg st.data .rsi).toNat = 8) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 5482) ∧ ∃ σ'' lines'' wb, AtCopy c F z Fs Cs pv s sp bytes σ'' lines'' sb wb st'.data) ∨ BalanceRefused k s0 st') st := by
  have hS1 : S0 + 73728 ≤ c.S := hS
  have hS2 : 2464 ≤ c.S := by omega
  obtain ⟨ka, hka⟩ : ∃ ka, Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka := hB.list (_, _) (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? (i := 4) rfl, List.mem_of_getElem? (i := 42) rfl⟩)
  obtain ⟨-, -, -, -, -, -, hmal, -, -, hpma, -⟩ := hB.contracts.1
  have hra := ProverAsm.Runtime.X64.RustAlloc.rust_alloc_spec hka (hmal.up (Nat.le_add_right S0 16)) hpma le_rfl
  obtain ⟨a1, a2⟩ := g1.allocPre (Sr := S0 + 16) (by omega) hE
  have hrun := hra σ' st.data ⟨a1, by rw [rdi]; decide, ⟨3, rsi⟩, a2⟩
  simp only [rdi, rsi] at hrun
  rw [show (⟨st.data, Kraken.label! rustAllocLabel⟩ : MachineState) = st by rw [← hpc]] at hrun
  refine (eventually_reaches (h.pre.alloc (Sr := S0 + 16) (L := frOf [(0, 0, 8), (1, 0, 24)]) (Y := []) (k := k) (i := 5482) (fun b hb ↦ by cases hb) (by omega) hE g1 g2 (by simpa only [List.append_nil] using g3) (by decide) (by decide) hret hrun)).bind fun st2 ⟨⟨hpc2, hsp2, s1, s2, reg2, σ2, hc2⟩, hr2⟩ ↦ ?_
  rcases hc2 with ⟨h0, hb2⟩ | ⟨h0, -, hb2⟩
  swap
  · exact .done _ (.inl ⟨hpc2, σ2, lines, reg st2.data .rax, hb2, rfl, h0, s1.fw h.buf (by decide) (by omega), (Eqs.ofOwn s2.own (.inr ⟨_, List.mem_singleton_self _, rfl, by rw [slots_len]⟩)).es g4⟩)
  have msym : "memcpy" ∈ runtimeSyms := by decide +kernel
  obtain ⟨hg, hgw⟩ := got_region hE hb2.ctx.body msym
  let vs : List (BitVec 64) := [gotAddr "memcpy", reg st2.data .rax, F.w]
  have hrs : Share.atA.regions (ghosts c.m0 2456 vs) = frameReg c.m0 2456 64 :: [(gotAddr "memcpy", 8)] := rfl
  refine hb2.ctx.body.go (A := Share.atA) (vs := vs) hE hS2 hp Share.wA hrs hg (List.pairwise_singleton _ _) hpc2 ⟨hb2.ctx.body.call.rsp.trans (body_rsp 2456), rfl, trivial⟩ ⟨⟨rfl, hgw⟩, ⟨rfl, fwin hb2.ctx.wPtr rfl⟩, trivial⟩ trivial ⟨rfl, trivial⟩ trivial trivial
    ⟨trivial, rfl, trivial⟩ ⟨fun st3 hl3 hr3 ↦ ?_, fun st3 hl3 hr3 ↦ ?_, trivial⟩
  · obtain ⟨q1, -⟩ := hb2.walk (wb := []) (bs := []) (lim := []) hE hS2 hrs hg (List.pairwise_singleton _ _) hl3 (by decide +kernel) (by decide +kernel) (fun p hp ↦ by cases hp) (fun b hb ↦ by cases hb) (fun b hb ↦ by cases hb) (by decide)
    refine (eventually_reaches (null_exit hE hS2 hp q1 (.inr hl3.2.2))).mono fun st4 ⟨h4, hr4⟩ ↦ .inr ?_
    exact null_stop hB rust_site rfl hr hpc hret hr2 hpc2 hsp2 h0 (hr3.trans hr4) h4
  · have := hl3.2.1.1
    simp only [SBool.eval, Sym.eval] at this
    rw [and_self64] at this
    exact absurd (congrArg BitVec.toNat h0) (of_decide_eq_false (BackWalks.eq_zero this).symm)

/-- **The slots from `j` on, and the weights' allocation** (directives 5448 to 5481). -/
theorem slots_loop (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hS : busStack S0 ≤ c.S) (hbud : c.rt.budget = S0) (ho : c.sc.off = offS) (hE : AtEntry c) (hp : Placed balanceCode k) (hP : BlockPlace c p) (hk1 : c.a.L.logBytecode ≤ s.point.length)
    (hk2 : 0 < s.point.length) : ∀ (d j : Nat) (_ : j + d = 15) {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {st : MachineState} (_ : AtSlot c F z Fs Cs pv s sp bytes σ' lines sb p j st.data) (_ : st.pc = Host.addrOf (k + 5448)) (_ : Reaches s0 st),
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 5482) ∧ ∃ σ'' lines'' wb, AtCopy c F z Fs Cs pv s sp bytes σ'' lines'' sb wb st'.data) ∨ BalanceRefused k s0 st') st := by
  have hS1 : S0 + 73728 ≤ c.S := hS
  have hS2 : 2464 ≤ c.S := by omega
  intro d
  induction d with
  | zero => ?_
  | succ d ih => ?_
  all_goals
    intro j hj σ' lines st h hpc hr
    refine (eventually_reaches (value_step hB hS hbud ho hE hp hP hk1 hk2 h (by omega) hpc hr)).bind fun st1 ⟨h1, hr1⟩ ↦ h1.elim (fun ⟨pc1, σ1, l1, a1, v1⟩ ↦ ?_) fun h ↦ .done _ (.inr h)
    refine slot_step hS hE hp a1 (by omega) rfl v1 pc1 (fun hlt st2 pc2 a2 hr2 ↦ ?_) fun _ st2 pc2 ret2 rdi rsi b2 s2 t2 e2 hr2 ↦ last_alloc hB hS hE hp a1 b2 s2 t2 e2 pc2 ret2 rdi rsi ((hr.trans hr1).trans hr2)
  · exact absurd hlt (by omega)
  · exact ih (j + 1) (by omega) a2 pc2 ((hr.trans hr1).trans hr2)

#guard_axioms slots_loop

end

end

end ProverAsm.Bus.X64.Balance.CutState
