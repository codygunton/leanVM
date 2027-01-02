module

public import ProverAsm.Bus.X64.Table.Prove.Bind.Step
import ProverAsm.Bus.X64.Table.Prove.Bind.Weights
import all ProverAsm.Bus.X64.Table.Prove.Bind.Weights
import ProverAsm.Bus.X64.Table.Prove.Product
import ProverAsm.Bus.X64.Table.Prove.Eval.Proof
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Bus.X64.Kit
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# A turn of the loop that binds the challenge: the table's weight (3499 to 3495 or 3553), and the next turn

- `weight`: the weight of a waiting table is multiplied by the challenge, and the turn is over; that of an active one by the factor. After the last round the states stay as they are.
- `turn`: from the end of a turn to the next table, or out of the loop.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Bind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Mle (F192.ofE)
open ProverX64V3Clmul.Field.Powers (xr eval_xr)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- An active table whose weight is done. -/
abbrev weighted (c : TCall) (r i : Nat) (d : Driver) (rk : E) : Table := { tabOf c.a r i d with weight := (tabOf c.a r i d).weight * (1 + c.a.zeta.getD (varAt c.a r) 0 + rk) }

/-- Table `i`, bound. -/
abbrev bound (c : TCall) (r i : Nat) (d : Driver) (rk : E) : Table := bindAll c.a.zeta (varAt c.a r) rk (shrinkEqHigh d.eqr) (tabOf c.a r i d)

end

/-- The products that the walk leaves. -/
abbrev wS (S : SState) (x y z xy yz xz : Sym) : Prop :=
  hasWord turnT S 1 200 (p0 (.var 25) (.var 26) (.var 27) x y z xy yz) = true ∧ hasWord turnT S 1 208 (p1 (.var 25) (.var 26) (.var 27) x y z xy yz) = true ∧ hasWord turnT S 1 216 (p2 (.var 25) (.var 26) (.var 27) x y xz) = true

theorem weight_wait : wS wTurn.S0 (.var 28) (.var 29) (.var 30) (xr (.var 29) (.var 28)) (xr (.var 30) (.var 29)) (xr (.var 30) (.var 28)) := by decide +kernel
theorem weight_act : wS wTurn.S1 (.var 31) (.var 32) (.var 33) (xr (.var 31) (.var 32)) (xr (.var 32) (.var 33)) (xr (.var 31) (.var 33)) := by decide +kernel

/-- **The weight of table `i`.** -/
public theorem weight [Host] {c : TCall} {k r i : Nat} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {rk : E} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr} (he : Entry c)
    (hp : Placed tableCode k) (hS : 3952 ≤ c.S) :
    Stretch k 3499 (BindCut c r i σ' lines P d rk sp bytes pv) fun st ↦
      At k 3495 (fun m ↦ Held c r i (rowsAt c.a (r + 1)) (bound c r i d rk) σ' lines P d rk sp bytes pv m ∧ Regs i P m) st ∨
        At k 3553 (fun m ↦ Held c r i (rowsAt c.a r) (weighted c r i d rk) σ' lines P d rk sp bytes pv m ∧ Regs i P m ∧ 0 < varAt c.a r ∧ varAt c.a r < (tabOf c.a r i d).tau) st := by
  intro m h
  have H : HomeC c := he.home hS
  obtain ⟨h0, g⟩ := h.held he
  have hk := h0.keptC H
  have hi := h.lt
  have hr := h.words.lt
  have hn := he.small
  have hv : varAt c.a r < 56 := by unfold varAt; omega
  obtain ⟨hT, hbl⟩ := h0.table he
  obtain ⟨t56, hsz, -⟩ := he.active hr h.run hi
  obtain ⟨hd6, -, -⟩ := he.drawn_sizes hr h.run
  obtain ⟨s1, s2⟩ := h0.rec_seen H
  obtain ⟨n1, ⟨n2, n3⟩, n4⟩ := Eval.nib_word he H hk
  have hro : (addrOf ".LCPI336_5", 16) ∈ inputs c ++ consts := List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr
    ⟨(".LCPI336_5", reduceNibbles), by simp [tableRodata, tableConsts], rfl⟩))))
  have hap : Apart (addrOf ".LCPI336_5") 16 (recOf P i) tableBytes := by
    refine ProverAsm.Runtime.Fragment.apart_of_disjoint (by decide) (by decide) n1.noWrap s1.noWrap fun q hq hq' ↦ ?_
    obtain ⟨b, hb, hx⟩ := (s2 q hq').2
    exact not_both_of_apart (he.ro_own H hk hro (Nat.succ_pos 15) hb) n1.noWrap (own_live hk hb).2.1 hq hx
  let w := (tabOf c.a r i d).weight
  let f : E := 1 + c.a.zeta.getD (varAt c.a r) 0 + rk
  let V : BitVec 64 := BitVec.ofNat 64 (varAt c.a r)
  let U : BitVec 64 := BitVec.ofNat 64 (tabOf c.a r i d).tau
  let vs : List (BitVec 64) := [recOf P i, off P.tables (tableBytes * 6), addrOf ".LCPI336_5", V, U, 0, (F192.ofE w).c0, (F192.ofE w).c1, (F192.ofE w).c2, (F192.ofE rk).c0, (F192.ofE rk).c1, (F192.ofE rk).c2,
    (F192.ofE f).c0, (F192.ofE f).c1, (F192.ofE f).c2]
  have hrs : turnT.regions (gh c vs) = frameReg c.m0 :: [(recOf P i, 224), (addrOf ".LCPI336_5", 16)] := rfl
  have gz : ∀ o j : Nat, gf c.m0 o + BitVec.ofNat 64 j = gf c.m0 (o + j) := fun o j ↦ (gf_add c.m0 o j).symm
  have C := h.drawn.challenge.1
  obtain ⟨⟨⟨f0, f1⟩, f2⟩, f01, f02, f12⟩ := h.factor
  have w8 : ∀ (o : Nat) (x y : BitVec 64), ProverAsm.Runtime.WordAt m.dmem (recOf P i + BitVec.ofNat 64 200 + BitVec.ofNat 64 o) 8 x.toNat → ByteWord m.dmem (recOf P i + BitVec.ofNat 64 (200 + o)) 8 x := fun o x _ hw ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hw
    exact .of hw rfl
  have W0 : ProverX64V3Clmul.Mle.EqEval.EAt m.dmem (off (recOf P i) 200) w := hT.weight
  -- What every leaf gives.
  have key : ∀ (st1 : MachineState) (S : SState) (T' : Table) (n' : Nat) (q : E) (x y z xy yz xz : Sym), Match (turnT.envAt k (gh c vs) m) S st1.data → wS S x y z xy yz xz →
      (x.eval (turnT.envAt k (gh c vs) m) = (F192.ofE q).c0 ∧ y.eval (turnT.envAt k (gh c vs) m) = (F192.ofE q).c1 ∧ z.eval (turnT.envAt k (gh c vs) m) = (F192.ofE q).c2 ∧
        xy.eval (turnT.envAt k (gh c vs) m) = (F192.ofE q).c0 ^^^ (F192.ofE q).c1 ∧ yz.eval (turnT.envAt k (gh c vs) m) = (F192.ofE q).c1 ^^^ (F192.ofE q).c2 ∧
          xz.eval (turnT.envAt k (gh c vs) m) = (F192.ofE q).c0 ^^^ (F192.ofE q).c2) →
      (S.reg .r14 = some (.lit 10293942005418276) ∧ S.reg .r15 = some (.ptr 1 0) ∧ S.reg .r12 = some (.var 20)) →
      KeptC c (depth c.m0) σ' lines (P.blocks c.a.n ++ pv.block 1) st1.data → Touch c [] P pv i m st1.data →
      (∀ q, ¬ scratchRet c.m0 c.S q → (∀ p ∈ [(1, 200, 224)], ∀ b n, (turnT.regions (gh c vs))[p.1]? = some (b, n) → ¬ (b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2)) → st1.data.dmem.get? q = m.dmem.get? q) →
      T' = { tabOf c.a r i d with weight := w * q } → (∀ v X, (tabOf c.a r i d).state = some X → (bufOf P i).state = some v → n' = rowsAt c.a r) →
      Held c r i n' T' σ' lines P d rk sp bytes pv st1.data ∧ Regs i P st1.data := by
    intro st1 S T' n' q x y z xy yz xz hM ⟨a0, a1, a2⟩ ⟨e0, e1, e2, e3, e4, e5⟩ ⟨g1, g2, g3⟩ k1 t1 same eT hrows
    subst eT
    have hreg : (turnT.regions (gh c vs))[1]? = some (recOf P i, 224) := by rw [hrs]; rfl
    obtain ⟨b0, b1, b2⟩ := eval_prod (turnT.envAt k (gh c vs) m) (a := .var 25) (b := .var 26) (c := .var 27) (p := w) (q := q) rfl rfl rfl e0 e1 e2 e3 e4 e5
    have l0 := leaf_word hM a0 hreg
    have l1 := leaf_word hM a1 hreg
    have l2 := leaf_word hM a2 hreg
    have hwr := s1.noWrap
    unfold NoWrap at hwr
    simp only [tableBytes] at hwr
    have sm : ∀ o n, o + n ≤ 200 → Same m.dmem st1.data.dmem (off (recOf P i) o) n := fun o n ho j hj ↦ by
      have e : (off (recOf P i) o + BitVec.ofNat 64 j).toNat = (recOf P i).toNat + (o + j) := by rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
      have hin : InRange (recOf P i) tableBytes (off (recOf P i) o + BitVec.ofNat 64 j) := (inRange_iff hwr).mpr (by rw [e]; omega)
      refine same _ (s1.stack _ hin) fun p hp b n hb ↦ ?_
      rw [List.mem_singleton.mp hp] at hb ⊢
      rw [hreg] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      rw [e]
      simp only
      omega
    refine ⟨h0.touch he H t1 k1 hk ?_ (by decide), (hM.regs _ (.lit 10293942005418276) g1), (hM.regs _ _ g2).trans ?_, (hM.regs _ (.var 20) g3).trans (show gh c vs 20 = _ from rfl)⟩
    · refine h0.table_of he t1 hk (fun o n h1 h2 ↦ ?_) rfl rfl rfl (hT.next.keep (Same.head (n := 200) (fun j hj ↦ ?_) (by decide))) ?_ ?_
      · exact sm o n (by omega)
      · have := sm 0 200 (by omega) j hj
        rwa [show off (recOf P i) 0 = recOf P i from BitVec.add_zero _] at this
      · have hst := hT.state
        have hE : StateAt m.dmem (off (recOf P i) 152) (tabOf c.a r i d).form.width n' (bufOf P i).state (tabOf c.a r i d).state := by
          cases hx : (tabOf c.a r i d).state with
          | none => cases hy : (bufOf P i).state <;> rw [hx, hy] at hst <;> exact hst
          | some X => cases hy : (bufOf P i).state with
            | none => rw [hx, hy] at hst; exact hst
            | some v => rw [hx, hy] at hst; rw [hrows v X hx hy]; exact hst
        refine hE.keep (sm 152 24 (by omega)) fun v hv ↦ Same.of_range fun q hq ↦ ?_
        have hv0 : 0 < v.2 := by have := Nat.lt_of_le_of_lt (Nat.zero_le _) hq; omega
        obtain ⟨a1, a2, a3, a4⟩ := h0.state_seen he H hv hv0
        refine same q (a2.stack q hq) fun p hp b n hb hx ↦ ?_
        rw [List.mem_singleton.mp hp] at hb hx
        rw [hreg] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        simp only at hx
        exact not_both_of_apart a4 s1.noWrap a2.noWrap ((inRange_iff (n := 224) hwr).mpr (by omega)) hq
      · refine ⟨b0 ▸ l0, ?_, ?_⟩
        · rw [off, BitVec.add_assoc]; exact b1 ▸ l1
        · rw [off, BitVec.add_assoc]; exact b2 ▸ l2
    · show recOf P i + BitVec.ofInt 64 0 = _
      rw [add_ofInt_zero]
  have cW : RegionsIn [(1, 224)] P i (P.blocks c.a.n ++ pv.block 1) (turnT.regions (gh c vs)) := fun p hp ↦ by
    rw [List.mem_singleton.mp hp]
    refine ⟨Nat.one_ne_zero, fun b n hb ↦ ?_⟩
    rw [hrs] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    exact ⟨Nat.le_refl _, s2⟩
  have fa : f = 1 + c.a.zeta.getD (varAt c.a r) 0 + rk := rfl
  have hV : V.toNat = varAt c.a r := ofNat_word (by omega)
  have hU : U.toNat = (tabOf c.a r i d).tau := ofNat_word (by omega)
  refine bind_walk (st := ⟨m, _⟩) [(1, 224)] H rfl hk h.rounds.body.rbp hp wTurn hrs ⟨s1, n1, trivial⟩ ⟨⟨.inr hap.symm, trivial⟩, trivial, trivial⟩ cW rfl rfl ⟨h.r14, h.r15.trans (add_ofInt_zero _).symm, h.r12, trivial⟩
    ⟨frame_in H hrs (.ofNat h.words.var.1), .ofNat (ProverAsm.Bus.X64.wordAt_of_usizeAt hT.tau), .of W0.1 rfl, w8 8 _ 0 W0.2.1, w8 16 _ 0 W0.2.2, frame_in H hrs (.of C.1 rfl),
      frame_in H hrs (.of (gz 448 8 ▸ C.2.1) rfl), frame_in H hrs (.of (gz 448 16 ▸ C.2.2) rfl), frame_in H hrs (.of f0 rfl), frame_in H hrs (.of (gz 1376 8 ▸ f1) rfl), frame_in H hrs (.of f2 rfl),
      frame_in H hrs (.of (gz 1760 8 ▸ f01) (congrArg BitVec.toNat (eval_xr _ _ _))), frame_in H hrs (.of f02 (congrArg BitVec.toNat (eval_xr _ _ _))),
      frame_in H hrs (.of (gz 1728 8 ▸ f12) (congrArg BitVec.toNat (eval_xr _ _ _))), n2, n3, trivial⟩ ⟨rfl, trivial⟩ trivial (fun _ h ↦ by cases h) (fun p hp ↦ ?_) ⟨trivial, trivial, trivial, trivial⟩ (Reaches.refl _)
    ⟨⟨8, [], [(1, 200, 224)], depth c.m0, by decide +kernel, by omega, fun st1 hl _ k1 t1 same ↦ ?_⟩, ⟨8, [], [(1, 200, 224)], depth c.m0, by decide +kernel, by omega, fun st1 hl _ k1 t1 same ↦ ?_⟩,
      ⟨8, [], [(1, 200, 224)], depth c.m0, by decide +kernel, by omega, fun st1 hl _ k1 t1 same ↦ ?_⟩, trivial⟩
  · rcases List.mem_append.mp hp with hp | hp
    · exact frame_bounds H hrs (bs := [(448, 16), (1376, 16), (1728, 16), (1760, 16)]) (by decide) p hp
    rw [List.mem_singleton.mp hp]
    show ((addrOf ".LCPI336_5" + BitVec.ofInt 64 0) &&& 15#64).toNat < 1
    rw [add_ofInt_zero, BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  all_goals have ec := hl.2.1.1
  -- A waiting table.
  · change (CmpOp.ult.apply .W64 U V || CmpOp.eq.apply .W64 U V) = true at ec
    rw [ult64, eq64, hU, hV, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at ec
    have hle : (tabOf c.a r i d).tau ≤ varAt c.a r := ec.elim Nat.le_of_lt fun e ↦ by rw [← hU, ← hV, e]
    have hnone := waits_none hr h.run hd6 hi hle
    exact .done _ (.inl (.inl ⟨hl.2.2, key st1 _ _ _ rk _ _ _ _ _ _ hl.1 weight_wait ⟨rfl, rfl, rfl, (eval_xr _ _ _).trans (BitVec.xor_comm _ _), (eval_xr _ _ _).trans (BitVec.xor_comm _ _), (eval_xr _ _ _).trans (BitVec.xor_comm _ _)⟩
      (by decide +kernel) k1 t1 same (by simp only [bound, bindAll, Nat.not_lt.mpr hle, ite_false, w]) fun _ _ hx _ ↦ by rw [hnone] at hx; cases hx⟩))
  -- The last round.
  · rw [show (turnT.envAt k (gh c vs) (⟨m, Host.addrOf (k + 3499)⟩ : MachineState).data) = turnT.envAt k (gh c vs) m from rfl] at ec
    change CmpOp.eq.apply .W64 (BinOp.and.apply .W64 V V) (BitVec.ofNat 64 0) = true at ec
    rw [zero64, decide_eq_true_eq] at ec
    have hz : varAt c.a r = 0 := by rw [← hV, ec]; rfl
    have ea := hl.2.1.2.1
    change (CmpOp.ult.apply .W64 U V || CmpOp.eq.apply .W64 U V) = false at ea
    rw [ult64, eq64, hU, hV, Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not] at ea
    have hlt : varAt c.a r < (tabOf c.a r i d).tau := Nat.lt_of_le_of_ne (Nat.le_of_not_lt ea.1) fun e ↦ ea.2 (BitVec.eq_of_toNat_eq (by rw [hU, hV, e]))
    have hrow : rowsAt c.a (r + 1) = rowsAt c.a r := by
      have : varAt c.a (r + 1) = varAt c.a r := by unfold varAt at hz ⊢; omega
      unfold rowsAt
      rw [this]
    exact .done _ (.inl (.inl ⟨hl.2.2, key st1 _ _ _ f _ _ _ _ _ _ hl.1 weight_act ⟨rfl, rfl, rfl, eval_xr _ _ _, eval_xr _ _ _, eval_xr _ _ _⟩ (by decide +kernel) k1 t1 same
      (by simp only [bound, bindAll, hlt, ite_true, show ¬ 0 < varAt c.a r by omega, ite_false, w, f]) fun _ _ _ _ ↦ hrow⟩))
  -- An active table.
  · change CmpOp.eq.apply .W64 (BinOp.and.apply .W64 V V) (BitVec.ofNat 64 0) = false at ec
    rw [zero64, decide_eq_false_iff_not] at ec
    have hz : 0 < varAt c.a r := Nat.pos_of_ne_zero fun e ↦ ec (BitVec.eq_of_toNat_eq (by rw [hV, e]; rfl))
    have ea := hl.2.1.2.1
    change (CmpOp.ult.apply .W64 U V || CmpOp.eq.apply .W64 U V) = false at ea
    rw [ult64, eq64, hU, hV, Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not] at ea
    have hlt : varAt c.a r < (tabOf c.a r i d).tau := Nat.lt_of_le_of_ne (Nat.le_of_not_lt ea.1) fun e ↦ ea.2 (BitVec.eq_of_toNat_eq (by rw [hU, hV, e]))
    obtain ⟨a1, a2⟩ := key st1 _ _ _ f _ _ _ _ _ _ hl.1 weight_act ⟨rfl, rfl, rfl, eval_xr _ _ _, eval_xr _ _ _, eval_xr _ _ _⟩ (by decide +kernel) k1 t1 same rfl fun _ _ _ _ ↦ rfl
    exact .done _ (.inl (.inr ⟨hl.2.2, a1, a2, hz, hlt⟩))

/-- **The end of a turn.** -/
public theorem turn [Host] {c : TCall} {k r i : Nat} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {rk : E} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr} (he : Entry c)
    (hp : Placed tableCode k) (hS : 3952 ≤ c.S) :
    Stretch k 3495 (fun m ↦ Held c r i (rowsAt c.a (r + 1)) (bound c r i d rk) σ' lines P d rk sp bytes pv m ∧ Regs i P m) fun st ↦
      At k 3499 (BindCut c r (i + 1) σ' lines P d rk sp bytes pv) st ∨ At k 4697 (BoundCut c r σ' lines P d rk sp bytes pv) st := by
  rintro m ⟨h, g⟩
  have H : HomeC c := he.home hS
  have hk := h.keptC H
  have hi := h.lt
  have hw := (own_live hk (tables_mem (c := c) (P := P) (pv := pv))).2.1
  unfold NoWrap at hw
  simp only [tableBytes] at hw
  let vs : List (BitVec 64) := [recOf P i, off P.tables (tableBytes * 6)]
  have hrs : stepT.regions (gh c vs) = frameReg c.m0 :: [] := rfl
  have e1 : recOf P i + 224#64 = recOf P (i + 1) := by
    show P.tables + BitVec.ofNat 64 (tableBytes * i) + BitVec.ofNat 64 224 = P.tables + BitVec.ofNat 64 (tableBytes * (i + 1))
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  have n1 : (recOf P (i + 1)).toNat = P.tables.toNat + 224 * (i + 1) := by
    have hlt := P.tables.isLt
    have hin := (own_live hk (tables_mem (c := c) (P := P) (pv := pv))).2.2.2.2.2
    simp only [tableBytes] at hin
    exact toNat_add_ofNat _ _ (by simp only [tableBytes]; omega)
  have n2 : (off P.tables (tableBytes * 6)).toNat = P.tables.toNat + 224 * 6 := by
    have hin := (own_live hk (tables_mem (c := c) (P := P) (pv := pv))).2.2.2.2.2
    simp only [tableBytes] at hin
    exact toNat_add_ofNat _ _ (by simp only [tableBytes]; omega)
  refine table_walk (st := ⟨m, _⟩) H hk h.rounds.body.rbp hp wStep hrs trivial trivial rfl rfl ⟨g.r14, g.r15, g.r12, trivial⟩ trivial trivial trivial (fun _ h ↦ by cases h) (bs := []) rfl rfl ⟨trivial, trivial, trivial⟩
    (Reaches.refl _) ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl _ k1 s1 ↦ ?_⟩, ⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl _ k1 s1 ↦ ?_⟩, trivial⟩
  all_goals
    have ec := hl.2.1.1
    have h1 := h.touch he H (.of_stay (P := P) (pv := pv) (i := i) s1 fun _ h ↦ h) k1 hk ((h.table he).1.keep (Same.of_range fun q hq ↦ ?_) fun b hb ↦ ?_) (by decide)
  · change CmpOp.eq.apply .W64 (BinOp.add.apply .W64 224#64 (recOf P i)) (off P.tables (tableBytes * 6)) = true at ec
    rw [add64, BitVec.add_comm, e1, eq64, decide_eq_true_eq] at ec
    have : i + 1 = 6 := by have := congrArg BitVec.toNat ec; omega
    exact .done _ (.inl (.inr ⟨hl.2.2, h1.last he (by omega)⟩))
  · obtain ⟨b, hb, hx⟩ := ((h.rec_seen H).2 q hq).2
    exact s1.blocks b hb q hx
  · exact s1.blocks.same (bufs_mem ((h.table he).2.symm ▸ hi) hb) le_rfl
  · change CmpOp.eq.apply .W64 (BinOp.add.apply .W64 224#64 (recOf P i)) (off P.tables (tableBytes * 6)) = false at ec
    rw [add64, BitVec.add_comm, e1, eq64, decide_eq_false_iff_not] at ec
    have : i + 1 < 6 := by
      refine Nat.lt_of_le_of_ne hi fun e ↦ ec ?_
      rw [show i + 1 = 6 from e]
    refine .done _ (.inl (.inl ⟨hl.2.2, h1.next he this ⟨(tmpl_reg hl (v := .lit 10293942005418276) (by decide +kernel)).trans rfl, (tmpl_reg hl (v := .bin .add .W64 (.lit 224) (.var 19)) (by decide +kernel)).trans ?_,
      tmpl_reg hl (v := .var 20) (by decide +kernel)⟩⟩))
    exact (add64 _ _).trans ((BitVec.add_comm _ _).trans e1)
  · obtain ⟨b, hb, hx⟩ := ((h.rec_seen H).2 q hq).2
    exact s1.blocks b hb q hx
  · exact s1.blocks.same (bufs_mem ((h.table he).2.symm ▸ hi) hb) le_rfl

#guard_axioms weight
#guard_axioms turn

end ProverAsm.Bus.X64.Table.Prove.Bind
