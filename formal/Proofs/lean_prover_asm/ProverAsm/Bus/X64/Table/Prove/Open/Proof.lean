module

public import ProverAsm.Bus.X64.Table.Prove.EqEntry
public import ProverAsm.Bus.X64.Table.Prove.Sizes
public import ProverAsm.Bus.X64.Table.Prove.Put
public import ProverAsm.Bus.X64.BodyKit.Libc
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Bus.X64.Table.Prove.ClaimKeep
import ProverAsm.Bus.X64.Table.Prove.RoundKeep
import ProverAsm.Bus.X64.Table.Prove.Open.Walks
import all ProverAsm.Bus.X64.Table.Prove.Open.Walks
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Runtime.Fragment
import ProverAsm.Mle.Eq
import ProverAsm.Heavy

/-!
# Before the rounds (1180 to 1303 or 5066)

`opening`: the six tables are built. The code makes the weights of the first round (`eq_table`) and a buffer of zeros for the point, and goes to the head of the first round, or to the claims when there is no round;
or an allocation was refused.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Open

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Mle (F192.ofE)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

/-! ## Numbers -/

/-- The last round's number, as the code computes it: one less, zero of zero. -/
theorem num_pred : ∀ n < 56, (if (!CmpOp.ult.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1)) = true then BinOp.sub.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1) else BitVec.ofNat 64 0) = BitVec.ofNat 64 (n - 1) := by heavy_decide

/-- The bytes of the point. -/
theorem num_size : ∀ n < 56, BinOp.add.apply .W64 (BinOp.mul.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 8)) (BinOp.mul.apply .W64 (BinOp.mul.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) =
    BitVec.ofNat 64 (24 * n) := by heavy_decide

/-- They are fewer than the greatest size of an allocation. -/
theorem num_limit : ∀ n < 56, (CmpOp.ult.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 384307168202282325) || CmpOp.eq.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 384307168202282325)) = true := by heavy_decide

theorem num_last : ∀ n < 56, 0 < n → BinOp.add.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 18446744073709551615) = BitVec.ofNat 64 (n - 1) := by heavy_decide

/-! The walk for `n` rounds unrolls `3 n` words, so the kernel checks the numbers of rounds in parts, one declaration
each: a check keeps all that it evaluated until its declaration ends. -/

private theorem fillWalk1 : (List.range' 1 27).all FillWalk = true := by heavy_decide
private theorem fillWalk2 : (List.range' 28 7).all FillWalk = true := by heavy_decide
private theorem fillWalk3 : (List.range' 35 5).all FillWalk = true := by heavy_decide
private theorem fillWalk4 : (List.range' 40 4).all FillWalk = true := by heavy_decide
private theorem fillWalk5 : (List.range' 44 4).all FillWalk = true := by heavy_decide
private theorem fillWalk6 : (List.range' 48 3).all FillWalk = true := by heavy_decide
private theorem fillWalk7 : (List.range' 51 3).all FillWalk = true := by heavy_decide
private theorem fillWalk8 : (List.range' 54 2).all FillWalk = true := by heavy_decide

/-- **The walk that fills the point's buffer**, for each number of rounds. -/
theorem fillWalk : ∀ n < 56, 0 < n → FillWalk n = true := by
  have h : (List.range' 1 55).all FillWalk = true := by
    rw [show List.range' 1 55 = List.range' 1 27 ++ List.range' 28 7 ++ List.range' 35 5 ++ List.range' 40 4 ++
      List.range' 44 4 ++ List.range' 48 3 ++ List.range' 51 3 ++ List.range' 54 2 from rfl]
    simp only [List.all_append, fillWalk1, fillWalk2, fillWalk3, fillWalk4, fillWalk5, fillWalk6, fillWalk7, fillWalk8,
      Bool.and_self]
  exact fun n hn h0 ↦ List.all_eq_true.1 h n (List.mem_range'_1.2 ⟨h0, by omega⟩)

theorem fill_walk {n : Nat} (hn : n < 56) (h0 : 0 < n) : ∃ lf, run tableCode ProverX64V3Clmul.Bus.TableSumcheckProve.jumpTargets [5066] (fillT n).i (fillT n).S = some [lf] ∧ FillOk n lf = true := by
  have h := fillWalk n hn h0
  unfold FillWalk at h
  split at h
  · rename_i lf he
    exact ⟨lf, he, h⟩
  · cases h

/-! ## Memory -/

/-- **Zeros**, from the words of their limbs. -/
theorem zeros_at {d : DataMem} {p : BitVec 64} {n : Nat} (hw : NoWrap p (24 * n)) (h : ∀ j < 3 * n, ProverAsm.Runtime.WordAt d (p + BitVec.ofNat 64 (8 * j)) 8 0) : Statement.Bus.EsAt d p (List.replicate n 0) := by
  have e : ∀ n : Nat, (List.replicate n (0 : E)).flatMap E.toBytes = List.replicate (24 * n) 0 := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, List.flatMap_cons, ih, Nat.mul_succ, Nat.add_comm, List.replicate_add]
      rfl
  refine ⟨by rw [List.length_replicate]; exact hw, fun i hi ↦ ?_⟩
  have hi' : i < 24 * n := by rwa [e, List.length_replicate] at hi
  have hb := ByteWord.of (v := 0#64) (h (i / 8) (by omega)) rfl (i % 8) (Nat.mod_lt _ (by decide))
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at hb
  rw [hb]
  simp only [e, List.getElem_replicate]
  exact congrArg some ((by decide : ∀ t < 8, Sym.byteOf 0#64 t = 0) _ (Nat.mod_lt _ (by decide)))

/-- **The tables have no state yet**, so that its number of rows says nothing. -/
theorem tables_fresh {d : DataMem} {p : BitVec 64} {a : TableArgs} {bufs : List TableBufs} {rows rows' : Nat → Nat} (h : TablesAt d p a bufs rows (driver0 a).tables) : TablesAt d p a bufs rows' (driver0 a).tables := by
  refine ⟨h.1, fun i hi ↦ ?_⟩
  have h' := h.2 i hi
  have hs : (driver0 a).tables[i].state = none := by simp [driver0, initTables]
  refine ⟨h'.next, h'.form, ?_, h'.cols, h'.tau, h'.weight⟩
  have := h'.state
  rw [hs] at this ⊢
  cases hb : (bufs.getD i default).state <;> rw [hb] at this
  · exact this
  · exact this.elim

/-- The code calls `eq_table`. -/
theorem eq_sub : (((callsIn tableCode 0 tableCode.length).filterMap (·.2)).filter fun l ↦ l ∉ stopEntries ∧ '@' ∉ l.toList).contains eqTableLabel = true := by
  set_option maxRecDepth 100000 in decide +kernel

/-- The first bytes of the constant one. -/
theorem one_word [Host] {c : TCall} (he : Entry c) (H : HomeC c) {f : Nat} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {m : MachineData} (hk : KeptC c f σ' lines own m) :
    Seen c.S c.m0 m.dmem (addrOf ".LCPI336_7", 4) ∧ ByteWord m.dmem (addrOf ".LCPI336_7") 4 1#64 := by
  have ht : (".LCPI336_7", [1, 0, 0, 0]) ∈ tableRodata := by simp [tableRodata, tableConsts]
  have hr : (addrOf ".LCPI336_7", 4) ∈ inputs c ++ consts := List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, ht, rfl⟩))))
  obtain ⟨h1, h2⟩ := he.ro_seen H hk hr (Nat.succ_pos _)
  have hb : BytesAt c.m0.dmem (addrOf ".LCPI336_7") [1, 0, 0, 0] := (he.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 _ ht).1.1
  refine ⟨h1, fun i hi ↦ (h2 _ (inRange_lt' hi)).trans ((hb i hi).trans ?_)⟩
  rw [← List.getElem?_eq_getElem]
  exact (by decide : ∀ i < 4, ([1, 0, 0, 0] : List UInt8)[i]? = some (Sym.byteOf 1#64 i)) i hi

/-- The places after this stretch: the head of the first round, or the end of no rounds. -/
@[expose] public def Next [Host] (c : TCall) (k : Nat) (pv : VecHdr) (st : MachineState) : Prop :=
  At k 1303 (fun m ↦ ∃ σ' lines P, RoundCut c 0 σ' lines P (driver0 c.a) c.a.ps.sponge [] pv m) st ∨ At k 5066 (fun m ↦ ∃ σ' lines P, FinalCut c σ' lines P (driver0 c.a) c.a.ps.sponge [] pv m) st

/-- What the walk before `eq_table` says at the call. -/
theorem forms_ok : (QuietAt wForms.S1 0 [(1344, 1368)] && decide (wForms.S1.reg .rdi = some (.ptr 0 1288)) && decide (wForms.S1.reg .rsi = some (.var 20)) && decide (wForms.S1.reg .r14 = some (.var 23)) &&
    decide (wForms.S1.reg .rbx = some (.var 19)) && decide (wForms.S1.reg .rdx = some (.ite (.not (.cmp .ult .W64 (.var 19) (.lit 1))) (.bin .sub .W64 (.var 19) (.lit 1)) (.lit 0))) &&
    hasWord formsT wForms.S1 0 1352 (.lit 6) && hasWord formsT wForms.S1 0 1360 (.var 22) && hasWord formsT wForms.S1 0 1368 (.lit 6)) = true := by heavy_decide

/-- **From the tables to the first round.** -/
public theorem opening [Host] {c : TCall} {k Sc Sr : Nat} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {pv : VecHdr} (he : Entry c) (hp : Placed tableCode k)
    (heq : EqTableAbort c.rt Sc c.tb c.cell c.sc.off) (hSc : 160 ≤ Sc) (hSe : eqStack Sc + 3840 + 112 ≤ c.S) (hmal : MallocSpec c.rt Sr) (htls : TlsGetAddrSpec c.rt Sr c.tb) (hplt : PltJmp "__tls_get_addr")
    (hSr : Sr + 3840 + 112 ≤ c.S) : Stretch k 1180 (FormsCut c σ' lines P pv) (Next c k pv) := by
  intro m h
  have H : HomeC c := he.home (by omega)
  have hB := h.body
  have k0 := hB.keptC H
  have hn := he.small
  have hz : c.a.n ≤ c.a.zeta.length := he.pre.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hz0 : Statement.Bus.EsAt c.m0.dmem (reg c.m0 .rdx) c.a.zeta := he.pre.2.2.2.2.2.2.2.2.2.2.2.1
  have hzl : c.a.zeta.length < 2 ^ 64 := by have := h.zeta.len.2; rw [← this]; exact wordOf_lt_pow _ _ 8
  have hsm : "malloc" ∈ runtimeSyms := by decide +kernel
  have hzm : (reg c.m0 .rdx, 24 * c.a.zeta.length) ∈ inputs c ++ consts := List.mem_append_left _ (List.mem_append_left _ (.tail _ (.head _)))
  have h6 : (driver0 c.a).tables.length = 6 := (he.sizes (r := 0) (Nat.zero_le _) rfl).1
  let ps := reg c.m0 .r8
  let N : BitVec 64 := BitVec.ofNat 64 c.a.n
  let Z : BitVec 64 := BitVec.ofNat 64 c.a.zeta.length
  let B := P.tabs ++ pv.block 1
  let vs1 : List (BitVec 64) := [N, reg c.m0 .rdx, Z, P.tables, ps]
  have hrs1 : formsT.regions (gh c vs1) = frameReg c.m0 :: [] := rfl
  have ok1 := forms_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok1
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨q1, odi⟩, osi⟩, o14⟩, obx⟩, odx⟩, w1344⟩, w1352⟩, w1360⟩ := ok1
  refine table_walk (st := ⟨m, _⟩) H k0 hB.rbp hp wForms hrs1 trivial trivial rfl rfl ⟨h.r14, trivial⟩
    ⟨frame_in H hrs1 (.ofNat h.buf.1), frame_in H hrs1 (.of h.buf.2 rfl), frame_in H hrs1 (.ofNat h.words0.n), frame_in H hrs1 (.ofNat h.zeta.len), frame_in H hrs1 (.of h.zeta.ptr rfl), trivial⟩
    trivial trivial (fun _ h ↦ by cases h) (bs := [(1344, 16)]) rfl (by decide) ⟨trivial, rfl, trivial⟩ (Reaches.refl _)
    ⟨⟨8, [(1344, 1368)], depth c.m0, by decide +kernel, by omega, fun st1 hl1 _ _ _ ↦ ?_⟩, ⟨0, [(1344, 1368)], depth c.m0 + 8, q1, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, trivial⟩
  -- The point has enough coordinates.
  · exfalso
    have hx := hl1.2.1.1
    change (!CmpOp.ult.apply .W64 (if (!CmpOp.ult.apply .W64 N (BitVec.ofNat 64 1)) = true then BinOp.sub.apply .W64 N (BitVec.ofNat 64 1) else BitVec.ofNat 64 0) Z &&
      !CmpOp.eq.apply .W64 (if (!CmpOp.ult.apply .W64 N (BitVec.ofNat 64 1)) = true then BinOp.sub.apply .W64 N (BitVec.ofNat 64 1) else BitVec.ofNat 64 0) Z) = true at hx
    rw [num_pred _ hn, ult64, eq64, ofNat_word (show c.a.n - 1 < 2 ^ 64 by omega), show Z.toNat = _ from ofNat_word hzl] at hx
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hx
    exact hx.2 (congrArg (BitVec.ofNat 64) (by omega))
  have rg1 := fun {q v} (hx : wForms.S1.reg q = some v) ↦ tmpl_reg hl1 hx
  have t1344 : FW c st1.data 1344 6 := tmpl_word H hrs1 hl1 (o := 1344) (v := .lit 6) w1344
  have t1352 : FW c st1.data 1352 P.tables.toNat := tmpl_word H hrs1 hl1 (o := 1352) (v := .var 22) w1352
  have t1360 : FW c st1.data 1360 6 := tmpl_word H hrs1 hl1 (o := 1360) (v := .lit 6) w1360
  -- The weights.
  let r := c.a.zeta.take (c.a.n - 1)
  have hrl : r.length = c.a.n - 1 := by rw [List.length_take]; omega
  have hsi : reg st1.data .rsi = reg c.m0 .rdx := rg1 osi
  have hz1 : Statement.Bus.EsAt st1.data.dmem (reg c.m0 .rdx) c.a.zeta := by
    by_cases h0 : c.a.zeta.length = 0
    · exact es_keep hz0 fun i hi ↦ by omega
    · exact es_keep hz0 (.of_range (he.ro_seen H k1 hzm (by simp only; omega)).2)
  refine eq_table_step (r := r) (o := 1280) H he.eqEntry heq hSc hSe k1 hl1.2.2.1 ((rg1 odi).trans (frame_ptr H hrs1 1280)) (by decide) ((rg1 odx).trans ?_) (by omega) (by rw [hsi]; exact es_take hz1 _)
    (by rw [hsi]; exact he.zeta_area H k1 hSe (by omega)) ?_ r1 (fun st' hr' hab ↦ .inr (refused_sub eq_sub r1 hl1.2.2.1 hr' hab)) fun st2 σ2 lines2 buf k2 a2 w0 w1 w2 hes _ _ ↦ ?_
  · rw [hrl]; exact num_pred _ hn
  · rw [hsi]
    by_cases h0 : r.length = 0
    · exact .inr h0
    · have hsn := (he.ro_seen H k1 hzm (by simp only; omega)).1
      refine .inl (Fragment.apart_of_disjoint (by decide) (by omega) (gf_wrap H (by decide)) (by have := hsn.noWrap; unfold NoWrap at this ⊢; simp only at this; omega) fun q h1 h2 ↦ ?_)
      obtain ⟨i, hi, rfl, -⟩ := gf_in h1 (by decide)
      exact hsn.stack _ (Nat.lt_of_lt_of_le h2 (by simp only; omega)) (gf_slot H hi)
  have s2 : Stay c [(1280, 1304)] B st1.data st2.data := Stay.after a2
  rw [hrl] at k2 w0 w2
  have hpc2 : st2.pc = Host.addrOf (k + 1195) := a2.pc.trans hl1.2.2.2
  have s12 := s1.trans s2 fun _ h ↦ h
  have rbp2 := s12.rbp.trans hB.rbp
  have rbx2 : reg st2.data .rbx = N := (a2.regs .rbx rfl).trans (rg1 obx)
  have r142 : reg st2.data .r14 = ps := (a2.regs .r14 rfl).trans (rg1 o14)
  have n2 : FW c st2.data 632 c.a.n := s12.word (os := [632]) (by decide) (by decide) h.words0.n
  let eb : BitVec 64 × Nat := (buf, 24 * 2 ^ (c.a.n - 1))
  have heb : 0 < eb.2 := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  let B2 := eb :: B
  have b2 : ∀ b ∈ B, b ∈ B2 := fun _ hb ↦ .tail _ hb
  let vs2 : List (BitVec 64) := [N, gotAddr "malloc", Z, P.tables, ps]
  by_cases h0 : c.a.n = 0
  -- No round.
  · have hrs3 : noneT.regions (gh c vs2) = frameReg c.m0 :: [] := rfl
    refine table_walk H k2 rbp2 hp wNone hrs3 trivial trivial hpc2 rfl ⟨r142, rbx2.trans (congrArg (BitVec.ofNat 64) h0), trivial⟩ ⟨frame_in H hrs3 (.ofNat (h0 ▸ n2)), trivial⟩ trivial trivial (fun _ h ↦ by cases h) (bs := []) rfl rfl
      ⟨trivial, trivial⟩ (Reaches.refl _) ⟨⟨8, [(1904, 1912), (312, 320), (1264, 1272)], depth c.m0, by decide +kernel, by omega, fun st3 hl3 _ k3 s3 ↦ .done _ (.inl (.inr ⟨hl3.2.2, σ2, lines2, { P with eqr := (buf, 2 ^ (c.a.n - 1)), chi := 8#64 }, ?_⟩))⟩, trivial⟩
    have tw := fun {o v} (hx : hasWord noneT wNone.S0 0 (o + 8) v = true) ↦ tmpl_word H hrs3 hl3 (o := o) (v := v) hx
    have s := s12.trans (s3.sub b2) fun _ h ↦ h
    have s23 := s2.trans (s3.sub b2) fun _ h ↦ h
    have hbl : ({ P with eqr := (buf, 2 ^ (c.a.n - 1)), chi := 8#64 } : Ptrs).blocks c.a.n = P.tabs ++ [eb] := by
      have e1 : decide (0 < 24 * 2 ^ (c.a.n - 1)) = true := decide_eq_true heb
      have e2 : decide (0 < 24 * c.a.n) = false := decide_eq_false (by omega)
      show P.tabs ++ [(buf, 24 * 2 ^ (c.a.n - 1)), (8#64, 24 * c.a.n)].filter _ = _
      simp only [List.filter_cons, List.filter_nil, e1, e2, ite_true, Bool.false_eq_true, ite_false]
      rfl
    have hpm : (({ P with eqr := (buf, 2 ^ (c.a.n - 1)), chi := 8#64 } : Ptrs).blocks c.a.n ++ [] ++ pv.block 1).Perm B2 := by
      rw [hbl, List.append_nil, List.append_assoc]
      exact List.perm_middle
    have hB3 := hB.stay he H s (k3.perm hpm) fun _ hb ↦ List.mem_append_right _ hb
    refine ⟨by rw [h0]; rfl, ⟨hB3, h.words0.stay s, ⟨⟨s23.word (os := [1344]) (by decide) (by decide) t1344, s23.word (os := [1352]) (by decide) (by decide) t1352, s23.word (os := [1360]) (by decide) (by decide) t1360⟩,
      ⟨s3.word (os := [1280]) (by decide) (by decide) w0, s3.word (os := [1288]) (by decide) (by decide) w1⟩, ⟨tw (o := 312) (v := .lit 8) (by decide +kernel), ?_⟩, tw (o := 1904) (v := .lit 384307168202282325) (by decide +kernel)⟩, ?_, ?_⟩, ?_⟩
    · have := tw (o := 1264) (v := .lit 0) (by decide +kernel)
      rw [h0]; exact this
    · exact tables_fresh ((tables_stay h.tables h6.le s fun _ hb ↦ List.mem_append_left _ hb :) : TablesAt st3.data.dmem P.tables c.a P.bufs _ _)
    · have e : (driver0 c.a).chi = [] := by show List.replicate c.a.n 0 = _; rw [h0]; rfl
      rw [e]
      exact ⟨(by decide : (8#64 : BitVec 64).toNat + 24 * 0 ≤ 2 ^ 64), fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
    · refine (tmpl_reg hl3 (show wNone.S0.reg .rbx = some (.lit 0) by decide +kernel)).trans ?_
      rw [h0]; rfl
  -- At least one round: the point's buffer.
  have hpos : 0 < c.a.n := Nat.pos_of_ne_zero h0
  have hrs3 : sizeT.regions (gh c vs2) = frameReg c.m0 :: [(gotAddr "malloc", 8)] := rfl
  have h24 : (BitVec.ofNat 64 (24 * c.a.n)).toNat = 24 * c.a.n := ofNat_word (by omega)
  have zt : CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 (24 * c.a.n)) (BitVec.ofNat 64 (24 * c.a.n))) (BitVec.ofNat 64 0) = false := by
    rw [zero64]
    exact decide_eq_false fun hx ↦ by rw [hx] at h24; exact absurd h24 (by show 0 ≠ _; omega)
  refine table_walk H k2 rbp2 hp wSize hrs3 ⟨got_seen H k2 hsm, trivial⟩ ⟨trivial, trivial⟩ hpc2 rfl ⟨r142, rbx2, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ trivial (fun _ h ↦ by cases h) (bs := []) rfl rfl
    ⟨trivial, rfl, trivial, trivial⟩ a2.reach
    ⟨⟨8, [(1904, 1912)], depth c.m0, by decide +kernel, by omega, fun st3 hl3 _ _ _ ↦ ?_⟩, ⟨0, [(1904, 1912)], depth c.m0 + 8, by decide +kernel, by omega, fun st3 hl3 r3 k3 s3 ↦ ?_⟩,
      ⟨8, [(1904, 1912)], depth c.m0, by decide +kernel, by omega, fun st3 hl3 _ _ _ ↦ ?_⟩, trivial⟩
  · show ByteWord st2.data.dmem (gotAddr "malloc" + BitVec.ofNat 64 0) 8 (Kraken.Labels.label! "malloc").toBitVec
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact got_label k2 hsm
  · exfalso
    have hx := hl3.2.1.1
    change CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BinOp.add.apply .W64 (BinOp.mul.apply .W64 N (BitVec.ofNat 64 8)) (BinOp.mul.apply .W64 (BinOp.mul.apply .W64 N (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)))
      (BinOp.add.apply .W64 (BinOp.mul.apply .W64 N (BitVec.ofNat 64 8)) (BinOp.mul.apply .W64 (BinOp.mul.apply .W64 N (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)))) (BitVec.ofNat 64 0) = true at hx
    rw [num_size _ hn, zt] at hx
    cases hx
  swap
  · exfalso
    have hx := hl3.2.1.1
    change (CmpOp.ult.apply .W64 N (BitVec.ofNat 64 384307168202282325) || CmpOp.eq.apply .W64 N (BitVec.ofNat 64 384307168202282325)) = false at hx
    rw [num_limit _ hn] at hx
    cases hx
  have rg3 := fun {q v} (hx : wSize.S1.reg q = some v) ↦ tmpl_reg hl3 hx
  have t1904 : FW c st3.data 1904 384307168202282325 := tmpl_word H hrs3 hl3 (o := 1904) (v := .lit 384307168202282325) (by decide +kernel)
  have hdi : (reg st3.data .rdi).toNat = 24 * c.a.n :=
    (congrArg BitVec.toNat ((rg3 (v := .bin .add .W64 (.bin .mul .W64 (.var 19) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.var 19) (.lit 8)) (.lit 2))) (by decide +kernel)).trans (num_size _ hn))).trans h24
  refine malloc_step H hmal hSr k3 hl3.2.2.1 hdi (by omega) r3 fun st4 σ4 own4 hown k4 a4 ↦ ?_
  have s4 : Stay c [] B2 st3.data st4.data := .after a4
  have r144 : reg st4.data .r14 = ps := (a4.regs .r14 rfl).trans (rg3 (v := .var 23) (by decide +kernel))
  have s24 := s3.trans s4 fun _ h ↦ h
  have n4 : FW c st4.data 632 c.a.n := s24.word (os := [632]) (by decide) (by decide) n2
  let vs4 : List (BitVec 64) := [N, reg st4.data .rax, Z, P.tables, ps]
  have hrs5 : chiT.regions (gh c vs4) = frameReg c.m0 :: [] := rfl
  refine table_walk H k4 (s24.rbp.trans rbp2) hp wChi hrs5 trivial trivial (a4.pc.trans hl3.2.2.2) rfl ⟨r144, rfl, trivial⟩ ⟨frame_in H hrs5 (.ofNat n4), trivial⟩ trivial trivial (fun _ h ↦ by cases h) (bs := []) rfl rfl
    ⟨trivial, trivial, trivial⟩ (Reaches.refl _) ⟨⟨8, [(312, 320), (1264, 1272)], depth c.m0, by decide +kernel, by omega, fun st5 hl5 r5 k5 s5 ↦ ?_⟩,
      ⟨8, [(312, 320), (1264, 1272)], depth c.m0, by decide +kernel, by omega, fun st5 hl5 r5 k5 s5 ↦ ?_⟩, trivial⟩
  -- The buffer was refused.
  · have hax : reg st4.data .rax = 0 := by
      have h := hl5.2.1.1
      change CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (reg st4.data .rax) (reg st4.data .rax)) (BitVec.ofNat 64 0) = true at h
      rw [zero64] at h
      exact of_decide_eq_true h
    refine table_walk (vs := []) H k5 (s5.rbp.trans (s24.rbp.trans rbp2)) hp wNull (rs := []) rfl trivial trivial hl5.2.2 rfl trivial trivial trivial trivial (fun _ h ↦ by cases h) (bs := []) rfl rfl
      ⟨rfl, trivial⟩ r5 ⟨⟨0, [], depth c.m0 + 8, by decide +kernel, by omega, fun st6 hl6 r6 _ _ ↦ .done _ (.inr ?_)⟩, trivial⟩
    have hx : RefusedExit st6 := refused_raw hl6.2.2.1 (by
      rw [show reg st6.data .rdi = BitVec.ofNat 64 8 from tmpl_reg hl6 (show wNull.S0.reg .rdi = some (.lit 8) by decide +kernel)]
      decide) ((hown.resolve_right fun h ↦ h.1 hax).2.2)
    exact refused_malloc (i := 1211) (by decide) hx (hl3.2.2.2 ▸ a4.answered (· = 0) hax st6 r6)
  obtain ⟨hax, rfl, -⟩ | ⟨-, -, rfl⟩ := hown
  · have h := hl5.2.1.1
    change CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (reg st4.data .rax) (reg st4.data .rax)) (BitVec.ofNat 64 0) = false at h
    rw [zero64] at h
    exact absurd hax (of_decide_eq_false h)
  have rg5 := fun {q v} (hx : wChi.S0.reg q = some v) ↦ tmpl_reg hl5 hx
  have t312 : FW c st5.data 312 (reg st4.data .rax).toNat := tmpl_word H hrs5 hl5 (o := 312) (v := .var 20) (by decide +kernel)
  have t1264 : FW c st5.data 1264 c.a.n := (ofNat_word (show c.a.n < 2 ^ 64 by omega)) ▸ (tmpl_word H hrs5 hl5 (o := 1264) (v := .var 19) (by decide +kernel) :)
  generalize hchi : reg st4.data .rax = chi at *
  let xb : BitVec 64 × Nat := (chi, 24 * c.a.n)
  let B3 := xb :: B2
  have b3 : ∀ b ∈ B2, b ∈ B3 := fun _ hb ↦ .tail _ hb
  -- It is filled with zeros.
  obtain ⟨lf, hw6, ok6⟩ := fill_walk hn hpos
  simp only [FillOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at ok6
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, hst6⟩, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩ := ok6
  have rbp5 := s5.rbp.trans (s24.rbp.trans rbp2)
  have hxm : xb ∈ B3 := .head _
  let vs6 : List (BitVec 64) := [chi, ps]
  have hrs6 : (fillT c.a.n).regions (gh c vs6) = frameReg c.m0 :: [xb] := rfl
  have hsn6 : ∀ r ∈ [xb], Seen c.S c.m0 st5.data.dmem r := fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact own_seen H k5 hxm
  have hsep6 : SepRo (fillT c.a.n).ro 1 [xb] := ⟨trivial, trivial⟩
  let env6 := (fillT c.a.n).envAt k (gh c vs6) st5.data
  have hregs6 : AllOf (fun q : Reg64 × Sym ↦ reg st5.data q.1 = q.2.eval env6) (fillT c.a.n).regs :=
    ⟨(k5.rsp.trans H.gf0.symm).trans (frame_ptr H hrs6 0).symm, rbp5, rg5 (v := .var 23) (by decide +kernel), rg5 (show wChi.S0.reg .rcx = some (.var 19) by decide +kernel), trivial⟩
  have hwords6 : AllOf (fun w : Write ↦ ByteWord st5.data.dmem (env6.base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval env6)) (fillT c.a.n).words :=
    ⟨frame_in H hrs6 (.of t312 (congrArg BitVec.toNat (add_ofInt_zero chi))), trivial⟩
  refine tmpl_walk (A := fillT c.a.n) H k5 hp hw6 hrs6 hsn6 hsep6 hl5.2.2 (fun _ hm ↦ mem_of_allOf hregs6 hm) (fun _ hm ↦ mem_of_allOf hwords6 hm) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
    (fun _ h ↦ by cases h) ⟨by show Stop.RetOk _ _ lf.stop; rw [hst6]; rfl, trivial⟩ (Reaches.refl _) ⟨fun st6 hl6 _ ↦ ?_, trivial⟩
  obtain ⟨k6, rbp6, f6, q6⟩ := leaf_put (f' := depth c.m0 + 8) H k5 rbp5 hrs6 hsn6 hsep6 hl6 g1 (by omega) g2 (lim := [(1, 0, 24 * c.a.n)]) g6 fun p hm ↦ by
    rw [List.mem_singleton.mp hm]
    refine ⟨Nat.one_ne_zero, fun b n hb ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some xb = some (b, n) from hb))
    exact ⟨le_rfl, fun q hq ↦ .inr ⟨_, hxm, hq⟩⟩
  have hxw := (own_live k5 hxm).2.1
  have same6 : ∀ q, ¬ scratchRet c.m0 c.S q → ¬ InRange chi (24 * c.a.n) q → st6.data.dmem.get? q = st5.data.dmem.get? q := fun q hq hx ↦ q6 q hq fun p hm b n hb ↦ by
    rw [List.mem_singleton.mp hm] at hb ⊢
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some xb = some (b, n) from hb))
    exact fun hx' ↦ hx ((inRange_iff hxw).mpr (by simpa using hx'))
  have hnx := (List.nodup_cons.mp (own_nodup k5)).1
  have s6 : Stay c [] B2 st5.data st6.data := ⟨rbp6, f6, fun b hb q hq ↦ same6 q (k5.own_stk H (b3 b hb) hq) fun hx ↦ hnx (by have e : b = xb := own_eq k5 (b3 b hb) hxm hq hx; exact (e ▸ hb : xb ∈ B2)),
    fun q hq ↦ same6 q (fun hx ↦ H.stk_blocks hx (inl_reg hq)) fun hx ↦ k5.own_rw H hxm hx hq⟩
  have hl6s := hl6.2.2
  rw [hst6] at hl6s
  have zs : Statement.Bus.EsAt st6.data.dmem chi (List.replicate c.a.n 0) := zeros_at hxw fun j hj ↦ leaf_word hl6.1 (g7 j hj) (show ((fillT c.a.n).regions (gh c vs6))[1]? = some xb from rfl)
  -- The thread's block.
  have hdi6 : reg st6.data .rdi = addrOf inTaskTlsIndexLabel := tmpl_reg hl6 g5
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ht, -, -⟩ := he.pre
  have hti : TlsIndexAt st6.data.dmem (reg st6.data .rdi) := hdi6 ▸ he.ro.tlsIndexAt H k6
    (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (.head _))))) ht
  refine tls_step H htls hplt hSr k6 hl6s.1 hti (Reaches.refl _) fun st7 σ7 hax7 k7 a7 ↦ ?_
  have s7 : Stay c [] B3 st6.data st7.data := (Stay.after (c := c) a7 :)
  have s57 := s6.trans (s7.sub b3) fun _ h ↦ h
  have rbp7 := s57.rbp.trans rbp5
  obtain ⟨one1, one2⟩ := one_word he H k7
  let vs7 : List (BitVec 64) := [N, ps, c.tb, addrOf ".LCPI336_7"]
  have hrs7 : tlsT.regions (gh c vs7) = frameReg c.m0 :: [(addrOf ".LCPI336_7", 4)] := rfl
  refine table_walk H k7 rbp7 hp wTls hrs7 ⟨one1, trivial⟩ ⟨trivial, trivial⟩ (a7.pc.trans hl6s.2) rfl ⟨(a7.regs .r14 rfl).trans (tmpl_reg hl6 g3), (a7.regs .rbx rfl).trans (tmpl_reg hl6 g4), hax7, trivial⟩
    ⟨?_, trivial⟩ ⟨rfl, trivial⟩ trivial (fun _ h ↦ by cases h) (bs := [(1888, 16), (192, 16), (1872, 16)]) rfl (by decide) ⟨trivial, trivial⟩ (Reaches.refl _)
    ⟨⟨8, [(88, 96), (1920, 1928), (1912, 1920), (1888, 1904), (192, 208), (1872, 1888), (1688, 1712), (1272, 1280)], depth c.m0, by decide +kernel, by omega, fun st8 hl8 _ k8 s8 ↦
      .done _ (.inl (.inl ⟨hl8.2.2, σ7, lines2, { P with eqr := (buf, 2 ^ (c.a.n - 1)), chi := chi }, ?_⟩))⟩, trivial⟩
  · show ByteWord st7.data.dmem (addrOf ".LCPI336_7" + BitVec.ofNat 64 0) 4 1#64
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact one2
  have tw := fun {o v} (hx : hasWord tlsT wTls.S0 0 (o + 8) v = true) ↦ tmpl_word H hrs7 hl8 (o := o) (v := v) hx
  have rg := fun {q v} (hx : wTls.S0.reg q = some v) ↦ tmpl_reg hl8 hx
  -- From each state to the last.
  have s78 := s7.trans s8 fun _ h ↦ h
  have s58 := s57.trans (s8.sub b3) fun _ h ↦ h
  have s48 := (s5.sub b3).trans s58 fun _ h ↦ h
  have s38 := s4.trans s48 fun _ h ↦ h
  have s28 := s3.trans s38 fun _ h ↦ h
  have s18 := s2.trans (s28.sub b2) fun _ h ↦ h
  have s := s1.trans s18 fun _ h ↦ h
  let P' : Ptrs := { P with eqr := (buf, 2 ^ (c.a.n - 1)), chi := chi }
  have hbl : P'.blocks c.a.n = P.tabs ++ [eb, xb] := by
    have e1 : decide (0 < 24 * 2 ^ (c.a.n - 1)) = true := decide_eq_true heb
    have e2 : decide (0 < 24 * c.a.n) = true := decide_eq_true (by omega)
    show P.tabs ++ [(buf, 24 * 2 ^ (c.a.n - 1)), (chi, 24 * c.a.n)].filter _ = _
    simp only [List.filter_cons, List.filter_nil, e1, e2, ite_true]
    rfl
  have hpm : (P'.blocks c.a.n ++ pv.block 1).Perm B3 := by
    rw [hbl, List.append_assoc]
    exact List.perm_middle.trans ((List.perm_middle.cons eb).trans (.swap xb eb _))
  have hB8 := hB.stay he H s (k8.perm hpm) fun _ hb ↦ List.mem_append_right _ hb
  have hsz : (driver0 c.a).eqr.size = 2 ^ (c.a.n - 1) := by show (eqTable r).size = _; rw [ProverAsm.Mle.eqTable_size, hrl]
  have e8 : ∀ o, tf c.m0 o + 8#64 = gf c.m0 (o + 8) := fun o ↦ (gf_add c.m0 o 8).symm
  refine ⟨hpos, rfl, ⟨hB8, h.words0.stay s, ⟨⟨s18.word (os := [1344]) (by decide) (by decide) t1344, s18.word (os := [1352]) (by decide) (by decide) t1352, s18.word (os := [1360]) (by decide) (by decide) t1360⟩,
      ⟨s28.word (os := [1280]) (by decide) (by decide) w0, s28.word (os := [1288]) (by decide) (by decide) w1⟩, ⟨s58.word (os := [312]) (by decide) (by decide) t312, s58.word (os := [1264]) (by decide) (by decide) t1264⟩,
      s38.word (os := [1904]) (by decide) (by decide) t1904⟩, ⟨?_, ?_, ?_, h.zeta.stay s⟩, ?_, ⟨?_, hsz.le, ?_⟩, ?_⟩,
    rg (v := .lit 0) (by decide +kernel), rg (v := .var 19) (by decide +kernel), rg (v := .lit 1) (by decide +kernel), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩, rg (v := .lit 0) (by decide +kernel), rg (v := .lit 0) (by decide +kernel)⟩
  · have := tw (o := 88) (v := .bin .add .W64 (.var 21) (.label inTaskDtpoffLabel)) (by decide +kernel)
    exact (congrArg (fun x : BitVec 64 ↦ ProverAsm.Runtime.WordAt st8.data.dmem (gf c.m0 88) 8 x.toNat) (add64 c.tb (addrOf inTaskDtpoffLabel))).mp this
  · have := tw (o := 1912) (v := .bin .add .W64 (.var 20) (.lit 8)) (by decide +kernel)
    exact (congrArg (fun x : BitVec 64 ↦ ProverAsm.Runtime.WordAt st8.data.dmem (gf c.m0 1912) 8 x.toNat) (add64 ps 8#64)).mp this
  · have := tw (o := 1920) (v := .bin .add .W64 (.var 19) (.lit 18446744073709551615)) (by decide +kernel)
    have e := (congrArg (fun x : BitVec 64 ↦ ProverAsm.Runtime.WordAt st8.data.dmem (gf c.m0 1920) 8 x.toNat) (num_last _ hn hpos)).mp this
    rwa [ofNat_word (show c.a.n - 1 < 2 ^ 64 by omega)] at e
  · exact tables_fresh ((tables_stay h.tables h6.le s fun _ hb ↦ List.mem_append_left _ hb :) : TablesAt st8.data.dmem P.tables c.a P.bufs _ _)
  · rw [hsz]
    exact s28.word (os := [1296]) (by decide) (by decide) w2
  · refine es_keep hes (s28.blocks.same (b := eb) (.head _) ?_)
    rw [Array.length_toList]
    exact Nat.mul_le_mul_left _ hsz.le
  · refine es_keep zs (s78.blocks.same (b := xb) (.head _) ?_)
    show 24 * (List.replicate c.a.n (0 : E)).length ≤ _
    rw [List.length_replicate]
  · exact tw (o := 1888) (v := .lit 1) (by decide +kernel)
  · rw [e8]; exact tw (o := 1896) (v := .lit 0) (by decide +kernel)
  · exact tw (o := 192) (v := .lit 0) (by decide +kernel)
  · rw [e8]; exact tw (o := 200) (v := .lit 0) (by decide +kernel)
  · exact tw (o := 1872) (v := .lit 0) (by decide +kernel)
  · rw [e8]; exact tw (o := 1880) (v := .lit 0) (by decide +kernel)
  · exact tw (o := 1272) (v := .lit 0) (by decide +kernel)

#guard_axioms opening

end ProverAsm.Bus.X64.Table.Prove.Open
