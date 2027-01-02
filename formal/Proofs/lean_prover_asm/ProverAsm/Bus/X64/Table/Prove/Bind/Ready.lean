module

public import ProverAsm.Bus.X64.Table.Prove.Bind.Weight
import ProverAsm.Bus.X64.Table.Prove.Bind.FoldWalks
import all ProverAsm.Bus.X64.Table.Prove.Bind.FoldWalks
import ProverAsm.Bus.X64.Table.Prove.Send.Proof
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Bus.X64.Kit
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# A turn of the loop that binds the challenge: before the fold (3553 to 3577, 3785 or 3853), and after it (4560 to 3495)

- `Ready`: an active table with its weight done, the challenge copied, `at_one` in R13. `ready`: to one of the three folds, by the number of rows. The table has a state, so the panic at 5609 is not reached.
- `Folded`: the state is folded, the message in the frame. `store`: it goes to the record, and the table is bound.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Bind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Mle (F192.ofE)
open ProverX64V3Clmul.Mle.EqEval (EAt)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- `at_one` of the next round's message: its coordinate is zero. -/
abbrev oneOf (c : TCall) (r : Nat) : Bool := decide (c.a.zeta.getD (varAt c.a r - 1) 0 = 0)

/-- **Before the fold of an active table.** -/
structure Ready [Kraken.Labels] (c : TCall) (r i : Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (rk : E) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop where
  held : Held c r i (rowsAt c.a r) (weighted c r i d rk) σ' lines P d rk sp bytes pv m
  regs : Regs i P m
  pos : 0 < varAt c.a r
  active : varAt c.a r < (tabOf c.a r i d).tau
  chal : EAt m.dmem (tf c.m0 976) rk
  r8 : reg m .r8 = P.eqr.1
  r9 : reg m .r9 = BitVec.ofNat 64 (2 ^ varAt c.a r / 2)
  one : (reg m .r13).setWidth 8 = if oneOf c r then 1#8 else 0#8
  byte : m.dmem.get? (gf c.m0 1016) = some (if oneOf c r then 1 else 0)

/-- What the fold of an active table gives. -/
abbrev foldOf (c : TCall) (r i : Nat) (d : Driver) (rk : E) (X : State) : State × E × E := foldAndMessage (tabOf c.a r i d).form X rk (2 ^ varAt c.a r) (shrinkEqHigh d.eqr) (oneOf c r)

/-- **After the fold**: the state `X` of the table is folded, its message in the frame. -/
structure Folded [Kraken.Labels] (c : TCall) (r i : Nat) (X : State) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (rk : E) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop where
  held : Held c r i (rowsAt c.a (r + 1)) { weighted c r i d rk with state := some (foldOf c r i d rk X).1 } σ' lines P d rk sp bytes pv m
  regs : Regs i P m
  pos : 0 < varAt c.a r
  active : varAt c.a r < (tabOf c.a r i d).tau
  state : (tabOf c.a r i d).state = some X
  msg : EAt m.dmem (tf c.m0 1152) (foldOf c r i d rk X).2.1 ∧ EAt m.dmem (tf c.m0 1176) (foldOf c r i d rk X).2.2

end

section
variable [Host] {c : TCall} {k r i n : Nat} {T : Table} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {rk : E} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr} {m m' : MachineData} {L : List (Nat × Nat)}

/-- `Held` across a step that writes the frame alone. -/
public theorem Held.stay (he : Entry c) (H : HomeC c) (h : Held c r i n T σ' lines P d rk sp bytes pv m) (s : Stay c L (P.blocks c.a.n ++ pv.block 1) m m')
    (k1 : KeptC c (depth c.m0) σ' lines (P.blocks c.a.n ++ pv.block 1) m') (hc : heldClear L = true := by decide) : Held c r i n T σ' lines P d rk sp bytes pv m' := by
  refine h.touch he H (.of_stay s fun _ h ↦ h) k1 (h.keptC H) ((h.table he).1.keep (Same.of_range fun q hq ↦ ?_) fun b hb ↦ s.blocks.same (bufs_mem ((h.table he).2.symm ▸ h.lt) hb) le_rfl) hc
  obtain ⟨b, hb, hx⟩ := ((h.rec_seen H).2 q hq).2
  exact s.blocks b hb q hx

omit [Host] in
/-- An element is zero when its limbs are. -/
theorem zero_limbs (x : E) : x = 0 ↔ (F192.ofE x).c0 = 0#64 ∧ (F192.ofE x).c1 = 0#64 ∧ (F192.ofE x).c2 = 0#64 := by
  refine ⟨fun h ↦ h ▸ ⟨rfl, rfl, rfl⟩, fun ⟨h0, h1, h2⟩ ↦ ?_⟩
  have e : ∀ y : E, (F192.ofE y).toE = y := fun _ ↦ rfl
  rw [← e x, ← e 0]
  refine congrArg _ ?_
  show (⟨(F192.ofE x).c0, (F192.ofE x).c1, (F192.ofE x).c2⟩ : FieldE.F192) = ⟨0#64, 0#64, 0#64⟩
  rw [h0, h1, h2]

omit [Host] in
/-- The test of a 32-bit number below `2 ^ 32`. -/
theorem ult32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : CmpOp.ult.apply .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  show ((BitVec.ofNat 64 a).setWidth 32).ult ((BitVec.ofNat 64 b).setWidth 32) = _
  rw [BitVec.ult_eq_decide, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  congr 2 <;> omega

omit [Host] in
theorem or64 (x y : BitVec 64) : BinOp.or.apply .W64 x y = x ||| y := by
  show BitVec.setWidth 64 (BitVec.setWidth 64 x ||| BitVec.setWidth 64 y) = _
  simp only [BitVec.setWidth_eq]

omit [Host] in
/-- The low byte of a register after a write to it. -/
theorem merge8 (x y : BitVec 64) : (BinOp.merge.apply .W8 x y).setWidth 8 = y.setWidth 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BinOp.apply, BitVec.replaceLow, low, Width.bits]
  change (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.drop x 8 ++ BitVec.setWidth 8 y))).getLsbD j = _
  simp only [BitVec.getLsbD_setWidth]
  erw [BitVec.getLsbD_append]
  simp [hj]
  omega

omit [Host] in
theorem eq32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : CmpOp.eq.apply .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a = b) := by
  show ((BitVec.ofNat 64 a).setWidth 32 == (BitVec.ofNat 64 b).setWidth 32) = _
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  constructor <;> intro h <;> omega

/-- **Before the fold.** -/
public theorem ready (he : Entry c) (hp : Placed tableCode k) (hS : 3952 ≤ c.S) :
    Stretch k 3553 (fun m ↦ Held c r i (rowsAt c.a r) (weighted c r i d rk) σ' lines P d rk sp bytes pv m ∧ Regs i P m ∧ 0 < varAt c.a r ∧ varAt c.a r < (tabOf c.a r i d).tau) fun st ↦
      At k 3785 (fun m ↦ Ready c r i σ' lines P d rk sp bytes pv m ∧ 4 ≤ varAt c.a r) st ∨ At k 3577 (fun m ↦ Ready c r i σ' lines P d rk sp bytes pv m ∧ varAt c.a r = 3) st ∨
        At k 3853 (fun m ↦ Ready c r i σ' lines P d rk sp bytes pv m ∧ varAt c.a r < 3) st := by
  rintro m ⟨h, g, h0, hact⟩
  have H : HomeC c := he.home hS
  have hk := h.keptC H
  have hi := h.lt
  have hr := h.words.lt
  have hn := he.small
  have hv : varAt c.a r < 56 := by unfold varAt; omega
  obtain ⟨-, hsz, hst⟩ := he.active hr h.run hi
  obtain ⟨X, hX⟩ := hst hact
  have gz : ∀ o j : Nat, gf c.m0 o + BitVec.ofNat 64 j = gf c.m0 (o + j) := fun o j ↦ (gf_add c.m0 o j).symm
  -- The coordinate of the next round.
  have hz0 : Statement.Bus.EsAt c.m0.dmem (reg c.m0 .rdx) c.a.zeta := he.pre.2.2.2.2.2.2.2.2.2.2.2.1
  have hzn : c.a.n ≤ c.a.zeta.length := he.pre.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hzl : varAt c.a r < c.a.zeta.length := by unfold varAt; omega
  have hzm : (reg c.m0 .rdx, 24 * c.a.zeta.length) ∈ inputs c ++ consts := List.mem_append_left _ (List.mem_append_left _ (.tail _ (.head _)))
  obtain ⟨z1, z2⟩ := he.ro_seen H hk hzm (by simp only; omega)
  let z : E := c.a.zeta.getD (varAt c.a r - 1) 0
  let q : BitVec 64 := reg c.m0 .rdx + BitVec.ofNat 64 (24 * (varAt c.a r - 1))
  have z3 : EAt m.dmem q z := by
    have := ProverAsm.Bus.X64.Table.Prove.Send.es_at hz0 (j := varAt c.a r - 1) (x := z) (by
      show _ = some (c.a.zeta.getD _ 0)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      rfl)
    refine ea_keep this fun j hj ↦ z2 _ ?_
    show InRange _ _ (reg c.m0 .rdx + BitVec.ofNat 64 _ + BitVec.ofNat 64 j)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_lt' (by simp only; omega)
  have hq := z1.part (o := 24 * (varAt c.a r - 1)) (k := 24) (by simp only; omega) (by decide)
  let Z := F192.ofE z
  let vs1 : List (BitVec 64) := [recOf P i, off P.tables (tableBytes * 6), 0, Z.c0, Z.c1, Z.c2, reg m .r13, q]
  have hrs1 : oneT.regions (gh c vs1) = frameReg c.m0 :: [(q, 24)] := rfl
  have bw : ∀ {d : DataMem} {a x : BitVec 64}, ProverAsm.Runtime.WordAt d a 8 x.toNat → ByteWord d (a + BitVec.ofNat 64 0) 8 x := fun hw ↦ by rw [show ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a from fun a ↦ BitVec.add_zero a]; exact .of hw rfl
  have hp536 : (off (reg c.m0 .rdx) (24 * varAt c.a r)) = q + BitVec.ofInt 64 24 := by
    show reg c.m0 .rdx + BitVec.ofNat 64 _ = reg c.m0 .rdx + BitVec.ofNat 64 _ + BitVec.ofNat 64 24
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  -- The second walk.
  have two : ∀ st1 : MachineState, st1.pc = Host.addrOf (k + 3562) → Reaches ⟨m, Host.addrOf (k + 3553)⟩ st1 → KeptC c (depth c.m0) σ' lines (P.blocks c.a.n ++ pv.block 1) st1.data →
      Stay c [] (P.blocks c.a.n ++ pv.block 1) m st1.data → Regs i P st1.data → (reg st1.data .r13).setWidth 8 = (if oneOf c r then 1#8 else 0#8) → Eventually (step1 Host.exe) (fun st ↦ (
      At k 3785 (fun m ↦ Ready c r i σ' lines P d rk sp bytes pv m ∧ 4 ≤ varAt c.a r) st ∨ At k 3577 (fun m ↦ Ready c r i σ' lines P d rk sp bytes pv m ∧ varAt c.a r = 3) st ∨
        At k 3853 (fun m ↦ Ready c r i σ' lines P d rk sp bytes pv m ∧ varAt c.a r < 3) st) ∨ TableRefused k ⟨m, Host.addrOf (k + 3553)⟩ st) st1 := by
    intro st1 hpc r1 k1 s1 g1 h13
    have h1 := h.stay he H s1 k1
    obtain ⟨hT, hbl⟩ := h1.table he
    obtain ⟨t1, t2⟩ := h1.rec_seen H
    obtain ⟨v, hvs⟩ : ∃ v, (bufOf P i).state = some v := by
      have := hT.state
      rw [show (weighted c r i d rk).state = some X from hX] at this
      cases hy : (bufOf P i).state with
      | none => rw [hy] at this; exact this.elim
      | some v => exact ⟨v, rfl⟩
    have hS1 : StateAt st1.data.dmem (off (recOf P i) 152) (tabOf c.a r i d).form.width (rowsAt c.a r) (some v) (some X) := by
      have := hT.state
      rwa [hvs, show (weighted c r i d rk).state = some X from hX] at this
    have hcap := hS1.1.2
    have hcl : v.2 < 2 ^ 60 := by
      have := hS1.2.2.1
      unfold NoWrap at this
      omega
    have e1 := h1.rounds.eqr.1
    rw [hsz] at e1
    have hC := h1.drawn.challenge.1
    have hpow : 2 ^ varAt c.a r / 2 < 2 ^ 64 := by have := he.half_lt r; omega
    let vs2 : List (BitVec 64) := [recOf P i, off P.tables (tableBytes * 6), P.eqr.1, BitVec.ofNat 64 (2 ^ varAt c.a r / 2), (F192.ofE rk).c0, (F192.ofE rk).c1, (F192.ofE rk).c2, BitVec.ofNat 64 v.2, BitVec.ofNat 64 (varAt c.a r), reg st1.data .r13]
    have hrs2 : copyT.regions (gh c vs2) = frameReg c.m0 :: [(recOf P i, 224)] := rfl
    have fin : ∀ (S : SState) (st2 : MachineState) (lim : List (Nat × Nat)), Match (copyT.envAt k (gh c vs2) st1.data) S st2.data → (S.reg .r14 = some (.lit 10293942005418276) ∧ S.reg .r15 = some (.ptr 1 0) ∧ S.reg .r12 = some (.var 20) ∧
        S.reg .r8 = some (.var 21) ∧ S.reg .r9 = some (.var 22) ∧ S.reg .r13 = some (.var 28)) → (hasWord copyT S 0 984 (.var 23) = true ∧ hasWord copyT S 0 992 (.var 24) = true ∧ hasWord copyT S 0 1000 (.var 25) = true) → ProverX64V3Clmul.Runtime.wroteAt 0 1024 1 (.un .trunc .W8 (.var 28)) S.mem = true →
        heldClear lim = true → KeptC c (depth c.m0) σ' lines (P.blocks c.a.n ++ pv.block 1) st2.data → Stay c lim (P.blocks c.a.n ++ pv.block 1) st1.data st2.data → Ready c r i σ' lines P d rk sp bytes pv st2.data := by
      intro S st2 lim hM ⟨a1, a2, a3, a4, a5, a6⟩ ⟨b0, b1, b2⟩ hb1 hcl2 k2 s2
      have hreg : (copyT.regions (gh c vs2))[0]? = some (frameReg c.m0) := by rw [hrs2]; rfl
      have w0 := leaf_word hM b0 hreg
      have w1 := leaf_word hM b1 hreg
      have w2 := leaf_word hM b2 hreg
      have sl : ∀ o, (frameReg c.m0).1 + BitVec.ofNat 64 (o + 8) = gf c.m0 o := fun o ↦ H.slot o
      rw [show (984 : Nat) = 976 + 8 from rfl, sl] at w0
      rw [show (992 : Nat) = 984 + 8 from rfl, sl] at w1
      rw [show (1000 : Nat) = 992 + 8 from rfl, sl] at w2
      refine ⟨h1.stay he H s2 k2 hcl2, ⟨(hM.regs _ _ a1).trans (show BitVec.ofNat 64 10293942005418276 = _ from rfl), (hM.regs _ _ a2).trans (add_ofInt_zero _), (hM.regs _ _ a3).trans (show gh c vs2 20 = _ from rfl)⟩, h0, hact,
        ⟨w0, ?_, ?_⟩, hM.regs _ _ a4, hM.regs _ _ a5, ?_, ?_⟩
      · rw [show tf c.m0 976 + 8#64 = gf c.m0 984 from gz 976 8]; exact w1
      · rw [show tf c.m0 976 + 16#64 = gf c.m0 992 from gz 976 16]; exact w2
      · rw [show reg st2.data .r13 = reg st1.data .r13 from hM.regs _ _ a6]; exact h13
      · have hb := hM.bytesAt_write hreg (show 1024 + 1 ≤ 3848 by decide) (ProverX64V3Clmul.Runtime.wroteAt_get hb1) 0 (by rw [List.length_map, List.length_range]; exact Nat.one_pos)
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, show (1024 : Nat) = 1016 + 8 from rfl, sl, List.getElem_map, List.getElem_range] at hb
        rw [hb]
        have e8 : (gh c vs2 28).setWidth 8 = (if oneOf c r then 1#8 else 0#8) := h13
        show some (Sym.byteOf (BitVec.setWidth 64 ((gh c vs2 28).setWidth 8)) 0) = _
        rw [e8]
        split <;> rfl
    refine table_walk H k1 (s1.rbp.trans h.rounds.body.rbp) hp wCopy hrs2 ⟨t1, trivial⟩ ⟨trivial, trivial⟩ hpc rfl ⟨g1.r14, g1.r15.trans (add_ofInt_zero _).symm, g1.r12, rfl, trivial⟩
      ⟨frame_in H hrs2 (.of h1.rounds.words1.eqr.2 rfl), frame_in H hrs2 (.ofNat e1), frame_in H hrs2 (.of hC.1 rfl), frame_in H hrs2 (.of (gz 448 8 ▸ hC.2.1) rfl), frame_in H hrs2 (.of (gz 448 16 ▸ hC.2.2) rfl),
        .ofNat (ProverAsm.Bus.X64.wordAt_of_usizeAt hcap), frame_in H hrs2 (.ofNat h1.words.var.2), trivial⟩ trivial trivial (fun _ h ↦ by cases h) (bs := [(448, 16), (976, 16)]) rfl (by decide) ⟨trivial, trivial, trivial, trivial, trivial⟩ r1
      ⟨⟨8, [(976, 1000)], depth c.m0, by decide +kernel, by omega, fun st2 hl _ k2 s2 ↦ ?_⟩, ⟨8, [(976, 1000), (1016, 1017)], depth c.m0, by decide +kernel, by omega, fun st2 hl _ k2 s2 ↦ ?_⟩,
        ⟨8, [(976, 1000), (1016, 1017)], depth c.m0, by decide +kernel, by omega, fun st2 hl _ k2 s2 ↦ ?_⟩, ⟨8, [(976, 1000), (1016, 1017)], depth c.m0, by decide +kernel, by omega, fun st2 hl _ k2 s2 ↦ ?_⟩, trivial⟩
    all_goals have ec := hl.2.1.1
    · change CmpOp.eq.apply .W64 (BitVec.ofNat 64 v.2) (BitVec.ofNat 64 18446744073709551615) = true at ec
      rw [eq64, decide_eq_true_eq] at ec
      have := congrArg BitVec.toNat ec
      rw [ofNat_word (by omega), ofNat_word (by decide)] at this
      omega
    · change (!CmpOp.ult.apply .W32 (BitVec.ofNat 64 (varAt c.a r)) (BitVec.ofNat 64 4)) = true at ec
      rw [ult32 (by omega) (by decide), Bool.not_eq_true', decide_eq_false_iff_not] at ec
      exact .done _ (.inl (.inl ⟨hl.2.2, fin _ st2 _ hl.1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) k2 s2, by omega⟩))
    · have ec2 := hl.2.1.2.1
      change (!CmpOp.eq.apply .W32 (BitVec.ofNat 64 (varAt c.a r)) (BitVec.ofNat 64 3)) = true at ec
      change (!CmpOp.ult.apply .W32 (BitVec.ofNat 64 (varAt c.a r)) (BitVec.ofNat 64 4)) = false at ec2
      rw [eq32 (by omega) (by decide), Bool.not_eq_true', decide_eq_false_iff_not] at ec
      rw [ult32 (by omega) (by decide), Bool.not_eq_false', decide_eq_true_eq] at ec2
      exact .done _ (.inl (.inr (.inr ⟨hl.2.2, fin _ st2 _ hl.1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) k2 s2, by omega⟩)))
    · change (!CmpOp.eq.apply .W32 (BitVec.ofNat 64 (varAt c.a r)) (BitVec.ofNat 64 3)) = false at ec
      rw [eq32 (by omega) (by decide), Bool.not_eq_false', decide_eq_true_eq] at ec
      exact .done _ (.inl (.inr (.inl ⟨hl.2.2, fin _ st2 _ hl.1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) k2 s2, ec⟩)))
  have bw2 : ∀ (o : Nat) {x : BitVec 64}, ProverAsm.Runtime.WordAt m.dmem (q + BitVec.ofNat 64 o) 8 x.toNat → ByteWord m.dmem (q + BitVec.ofNat 64 o) 8 x := fun _ _ hw ↦ .of hw rfl
  have hor : ∀ x y : BitVec 64, x ||| y = 0#64 → y = 0#64 ∧ x = 0#64 := fun x y h ↦ by
    refine ⟨BitVec.eq_of_getLsbD_eq fun j _ ↦ ?_, BitVec.eq_of_getLsbD_eq fun j _ ↦ ?_⟩ <;> have := congrArg (·.getLsbD j) h <;> simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this ⊢ <;> tauto
  refine table_walk (st := ⟨m, _⟩) H hk h.rounds.body.rbp hp wOne hrs1 ⟨hq, trivial⟩ ⟨trivial, trivial⟩ rfl rfl ⟨g.r14, g.r15, g.r12, rfl, trivial⟩
    ⟨frame_in H hrs1 (.of h.words.zetaM (congrArg BitVec.toNat hp536.symm)), bw z3.1, bw2 8 z3.2.1, bw2 16 z3.2.2, trivial⟩ trivial trivial (fun _ h ↦ by cases h) (bs := []) rfl rfl ⟨trivial, trivial, trivial⟩ (Reaches.refl _)
    ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl r1 k1 s1 ↦ two st1 hl.2.2 r1 k1 s1 ⟨(hl.1.regs _ (.lit 10293942005418276) (by decide +kernel)), hl.1.regs _ (.var 19) (by decide +kernel), hl.1.regs _ (.var 20) (by decide +kernel)⟩ ?_⟩,
      ⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl r1 k1 s1 ↦ two st1 hl.2.2 r1 k1 s1 ⟨(hl.1.regs _ (.lit 10293942005418276) (by decide +kernel)), hl.1.regs _ (.var 19) (by decide +kernel), hl.1.regs _ (.var 20) (by decide +kernel)⟩ ?_⟩, trivial⟩
  all_goals
    have ec := hl.2.1.1
    have hzz := zero_limbs z
  · change CmpOp.eq.apply .W64 (BinOp.or.apply .W64 Z.c1 Z.c0) (BitVec.ofNat 64 0) = true at ec
    rw [eq64, decide_eq_true_eq] at ec
    obtain ⟨c0, c1⟩ := hor _ _ ((or64 _ _).symm.trans ec)
    have e13 : reg st1.data .r13 = BinOp.merge.apply .W8 (reg m .r13) (if CmpOp.eq.apply .W64 Z.c2 (BitVec.ofNat 64 0) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) :=
      hl.1.regs _ (.bin .merge .W8 (.var 25) (.ite (.cmp .eq .W64 (.var 24) (.lit 0)) (.lit 1) (.lit 0))) (by decide +kernel)
    have hone : oneOf c r = decide (Z.c2 = 0#64) := decide_eq_decide.mpr (hzz.trans ⟨fun h ↦ h.2.2, fun h ↦ ⟨c0, c1, h⟩⟩)
    rw [e13, merge8, hone, eq64]
    show BitVec.setWidth 8 (if decide (Z.c2 = 0#64) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
    split <;> rfl
  · change CmpOp.eq.apply .W64 (BinOp.or.apply .W64 Z.c1 Z.c0) (BitVec.ofNat 64 0) = false at ec
    rw [eq64, decide_eq_false_iff_not] at ec
    have hone : oneOf c r = false := decide_eq_false fun e ↦ ec ((or64 _ _).trans (by rw [(hzz.mp e).1, (hzz.mp e).2.1]; rfl))
    rw [hone, show reg st1.data .r13 = BitVec.ofNat 64 0 from hl.1.regs _ (.lit 0) (by decide +kernel)]
    rfl

/-- **The message goes to the record.** -/
public theorem store (he : Entry c) (hp : Placed tableCode k) (hS : 3952 ≤ c.S) {X : State} :
    Stretch k 4560 (Folded c r i X σ' lines P d rk sp bytes pv) (At k 3495 fun m ↦ Held c r i (rowsAt c.a (r + 1)) (bound c r i d rk) σ' lines P d rk sp bytes pv m ∧ Regs i P m) := by
  intro m hF
  have H : HomeC c := he.home hS
  have h := hF.held
  have g := hF.regs
  have hk := h.keptC H
  obtain ⟨hT, hbl⟩ := h.table he
  obtain ⟨s1, s2⟩ := h.rec_seen H
  have gz : ∀ o j : Nat, gf c.m0 o + BitVec.ofNat 64 j = gf c.m0 (o + j) := fun o j ↦ (gf_add c.m0 o j).symm
  obtain ⟨⟨a0, a1, a2⟩, b0, b1, b2⟩ := hF.msg
  let A := F192.ofE (foldOf c r i d rk X).2.1
  let B := F192.ofE (foldOf c r i d rk X).2.2
  let vs : List (BitVec 64) := [recOf P i, off P.tables (tableBytes * 6), A.c0, A.c1, A.c2, B.c0, B.c1, B.c2]
  have hrs : storeT.regions (gh c vs) = frameReg c.m0 :: [(recOf P i, 224)] := rfl
  have cW : RegionsIn [(1, 224)] P i (P.blocks c.a.n ++ pv.block 1) (storeT.regions (gh c vs)) := fun p hp ↦ by
    rw [List.mem_singleton.mp hp]
    refine ⟨Nat.one_ne_zero, fun b n hb ↦ ?_⟩
    rw [hrs] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    exact ⟨Nat.le_refl _, s2⟩
  refine bind_walk (st := ⟨m, _⟩) [(1, 224)] H rfl hk h.rounds.body.rbp hp wStore hrs ⟨s1, trivial⟩ ⟨trivial, trivial⟩ cW rfl rfl ⟨g.r14, g.r15.trans (add_ofInt_zero _).symm, g.r12, trivial⟩
    ⟨frame_in H hrs (.of a0 rfl), frame_in H hrs (.of (gz 1152 8 ▸ a1) rfl), frame_in H hrs (.of (gz 1152 16 ▸ a2) rfl), frame_in H hrs (.of b0 rfl), frame_in H hrs (.of (gz 1176 8 ▸ b1) rfl), frame_in H hrs (.of (gz 1176 16 ▸ b2) rfl), trivial⟩
    trivial trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) ⟨trivial, trivial⟩ (Reaches.refl _) ⟨⟨8, [], [(1, 0, 56)], depth c.m0, by decide +kernel, by omega, fun st1 hl _ k1 t1 same ↦ .done _ (.inl ⟨hl.2.2, ?_⟩)⟩, trivial⟩
  have hreg : (storeT.regions (gh c vs))[1]? = some (recOf P i, 224) := by rw [hrs]; rfl
  have hwr := s1.noWrap
  unfold NoWrap at hwr
  simp only [tableBytes] at hwr
  have sm : ∀ o n, 56 ≤ o → o + n ≤ 224 → Same m.dmem st1.data.dmem (off (recOf P i) o) n := fun o n h1 ho j hj ↦ by
    have e : (off (recOf P i) o + BitVec.ofNat 64 j).toNat = (recOf P i).toNat + (o + j) := by rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
    refine same _ (s1.stack _ ((inRange_iff hwr).mpr (by rw [e]; omega))) fun p hp b n hb ↦ ?_
    rw [List.mem_singleton.mp hp] at hb ⊢
    rw [hreg] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    rw [e]
    simp only
    omega
  have rw8 := fun {o : Nat} {v : Sym} (hx : hasWord storeT wStore.S0 1 o v = true) ↦ leaf_word hl.1 hx hreg
  have eT : bound c r i d rk = { weighted c r i d rk with state := some (foldOf c r i d rk X).1, nextMessage := some (foldOf c r i d rk X).2 } := by
    simp only [bound, bindAll, hF.active, ite_true, hF.pos, Table.bind, hF.state]
  have z0 : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a ↦ BitVec.add_zero a
  have as : ∀ a b : Nat, off (recOf P i) a + BitVec.ofNat 64 b = recOf P i + BitVec.ofNat 64 (a + b) := fun a b ↦ by rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨h.touch he H t1 k1 hk ?_ (by decide), hl.1.regs _ (.lit 10293942005418276) (by decide +kernel), (hl.1.regs _ (.ptr 1 0) (by decide +kernel)).trans (add_ofInt_zero _), hl.1.regs _ (.var 20) (by decide +kernel)⟩
  rw [eT]
  refine h.table_of he t1 hk (fun o n h1 h2 ↦ sm o n (by omega) (by simp only [tableBytes] at h1; omega)) rfl rfl rfl ⟨?_, ⟨rw8 (o := 8) (v := .var 21) (by decide +kernel), ?_, ?_⟩, ⟨rw8 (o := 32) (v := .var 24) (by decide +kernel), ?_, ?_⟩⟩
    (hT.state.keep (sm 152 24 (by decide) (by decide)) fun v hv ↦ Same.of_range fun q hq ↦ ?_) (ea_keep hT.weight (sm 200 24 (by decide) (by decide)))
  · have := rw8 (o := 0) (v := .lit 1) (by decide +kernel)
    rw [z0] at this
    exact ProverAsm.Bus.X64.usizeAt_of_wordAt this (by decide)
  · exact (as 8 8).symm ▸ rw8 (o := 16) (v := .var 22) (by decide +kernel)
  · exact (as 8 16).symm ▸ rw8 (o := 24) (v := .var 23) (by decide +kernel)
  · exact (as 32 8).symm ▸ rw8 (o := 40) (v := .var 25) (by decide +kernel)
  · exact (as 32 16).symm ▸ rw8 (o := 48) (v := .var 26) (by decide +kernel)
  · have hv0 : 0 < v.2 := by have := Nat.lt_of_le_of_lt (Nat.zero_le _) hq; omega
    obtain ⟨a1, a2, a3, a4⟩ := h.state_seen he H hv hv0
    refine same q (a2.stack q hq) fun p hp b n hb hx ↦ ?_
    rw [List.mem_singleton.mp hp] at hb hx
    rw [hreg] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    simp only at hx
    exact not_both_of_apart a4 s1.noWrap a2.noWrap ((inRange_iff (n := 224) hwr).mpr (by omega)) hq

end

#guard_axioms ready
#guard_axioms store

end ProverAsm.Bus.X64.Table.Prove.Bind
