module

public import ProverAsm.Bus.X64.Table.Prove.Msg.State
public import ProverAsm.Bus.X64.Table.Prove.Msg.Lanes
import ProverAsm.Bus.X64.Table.Prove.Msg.TurnWalks
import all ProverAsm.Bus.X64.Table.Prove.Msg.TurnWalks
import ProverAsm.Bus.X64.Table.Prove.Eval.Proof
import ProverAsm.Bus.X64.Table.Prove.Send.Proof
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# A turn of the loop over the tables' messages: its head (1331 to 1354 or 1444), and the weighted sum (1354 to 1331)

- `enter`: the loop is over, or there is a table.
- `look`: a waiting table is passed; a table that has its message gives it (`Taken`); a table in its first active round has none, and no state (`Fresh`).
- `weigh`: the message times the table's weight goes to the sum, and the turn is over.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Msg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Mle (F192.ofE)
open ProverAsm.Bus.X64.Table.Prove.Bind (recOf bufOf)
open ProverX64V3Clmul.Field.Powers (xr eval_xr)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- **The message of table `i` is there** (directive 1354), the table and the waiting sum are those after it: its endpoint in XMM0 and RAX, its quadratic coefficient in XMM13 and R15. -/
structure Taken [Kraken.Labels] (c : TCall) (r i : Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop where
  turn : Turn c r i [] ((tabsAt c.a r i d).set i (taken c.a r i d).2.1) ((msgsAt c.a r i d).2.2 + (taken c.a r i d).2.2) (msgsAt c.a r i d).1.2 σ' lines P d sp bytes pv m
  active : varAt c.a r < (tab d i).tau
  saved : Saved c r i d m
  rbx : reg m .rbx = recOf P i
  r14 : reg m .r14 = recOf P (i + 1)
  r12 : reg m .r12 = off P.tables (tableBytes * 6)
  endpoint : Mm m .mm0 (F192.ofE (taken c.a r i d).1.1).c0 (F192.ofE (taken c.a r i d).1.1).c1 ∧ reg m .rax = (F192.ofE (taken c.a r i d).1.1).c2
  quadratic : Mm m .mm13 (F192.ofE (taken c.a r i d).1.2).c0 (F192.ofE (taken c.a r i d).1.2).c1 ∧ reg m .r15 = (F192.ofE (taken c.a r i d).1.2).c2

/-- **Table `i` is in its first active round** (directive 1444): it has neither a message nor a state. The coordinate `zeta[m]` is in XMM2, RAX and RCX, the weights in RDI and RSI; the loop's other registers are as at its
head. -/
structure Fresh [Kraken.Labels] (c : TCall) (r i : Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop where
  turn : Turn c r i [] (tabsAt c.a r i d) (msgsAt c.a r i d).2.2 (msgsAt c.a r i d).1.2 σ' lines P d sp bytes pv m
  tau : (tab d i).tau = varAt c.a r + 1
  none : (tab d i).nextMessage = none ∧ (tab d i).state = none
  rbx : reg m .rbx = recOf P i
  r13 : reg m .r13 = recOf P i
  r14 : reg m .r14 = recOf P (i + 1)
  r12 : reg m .r12 = off P.tables (tableBytes * 6)
  weights : reg m .rdi = P.eqr.1 ∧ reg m .rsi = BitVec.ofNat 64 d.eqr.size
  zeta : Mm m .mm2 (F192.ofE (c.a.zeta.getD (varAt c.a r) 0)).c0 (F192.ofE (c.a.zeta.getD (varAt c.a r) 0)).c1 ∧ reg m .rax = (F192.ofE (c.a.zeta.getD (varAt c.a r) 0)).c1 ∧
    reg m .rcx = (F192.ofE (c.a.zeta.getD (varAt c.a r) 0)).c2
  r15 : reg m .r15 = (F192.ofE d.k).c2
  endpoint : Mm m .mm1 (F192.ofE (msgsAt c.a r i d).1.1).c0 (F192.ofE (msgsAt c.a r i d).1.1).c1
  highs : Mm m .mm0 (F192.ofE (msgsAt c.a r i d).1.1).c2 (F192.ofE (msgsAt c.a r i d).1.2).c2

/-- The message in the record, if there is one: its tag and its words. -/
def tagOf : Option (E × E) → BitVec 64
  | none => 0#64
  | some _ => 1#64

end

public section

variable [Host] {c : TCall} {k r i : Nat} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr} {m : MachineData}

omit [Host] in
/-- A word that is there. -/
theorem word_self {d : DataMem} {a : BitVec 64} (h : ∀ j < 8, (d.get? (a + BitVec.ofNat 64 j)).isSome) : ∃ v, ByteWord d a 8 v := ⟨_, .ofNat (x := wordOf d a 8) ⟨h, rfl⟩⟩

omit [Host] in
theorem rec_next (P : Ptrs) (i : Nat) : recOf P i + 224#64 = recOf P (i + 1) := by
  show P.tables + BitVec.ofNat 64 (tableBytes * i) + BitVec.ofNat 64 224 = P.tables + BitVec.ofNat 64 (tableBytes * (i + 1))
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rfl

/-- The ghosts of the loop's registers: the limbs of the challenges' product and of the messages' sum so far. -/
@[expose] def sumGh (c : TCall) (r i : Nat) (d : Driver) : List (BitVec 64) :=
  [(F192.ofE d.k).c2, (F192.ofE (msgsAt c.a r i d).1.1).c0, (F192.ofE (msgsAt c.a r i d).1.1).c1, (F192.ofE (msgsAt c.a r i d).1.1).c2, (F192.ofE (msgsAt c.a r i d).1.2).c2]

/-- **The cut across a step that leaves everything but R14**, which is at table `i'` after it: no table between was active. -/
theorem MsgCut.step {m' : MachineData} {i' : Nat} (he : Entry c) (H : HomeC c) (h : MsgCut c r i σ' lines P d sp bytes pv m) (s : Stay c [] (P.blocks c.a.n ++ pv.block 1) m m')
    (hk : KeptC c (depth c.m0) σ' lines (P.blocks c.a.n ++ pv.block 1) m') (h' : i' ≤ 6)
    (e : (msgsAt c.a r i' d).1 = (msgsAt c.a r i d).1 ∧ tabsAt c.a r i' d = tabsAt c.a r i d ∧ (msgsAt c.a r i' d).2.2 = (msgsAt c.a r i d).2.2) (h14 : reg m' .r14 = recOf P i')
    (hr : reg m' .r11 = off (reg c.m0 .rdx) (24 * varAt c.a r) ∧ reg m' .rsi = BitVec.ofNat 64 (varAt c.a r) ∧ reg m' .r12 = off P.tables (tableBytes * 6) ∧ reg m' .r15 = (F192.ofE d.k).c2)
    (h1 : Mm m' .mm1 (F192.ofE (msgsAt c.a r i d).1.1).c0 (F192.ofE (msgsAt c.a r i d).1.1).c1) (h0 : Mm m' .mm0 (F192.ofE (msgsAt c.a r i d).1.1).c2 (F192.ofE (msgsAt c.a r i d).1.2).c2) :
    MsgCut c r i' σ' lines P d sp bytes pv m' := by
  obtain ⟨h6, hl⟩ := he.sizes h.words.lt.le h.run
  have hle := h.le
  obtain ⟨e1, e2, e3⟩ := e
  have hR := h.rounds.stay (h.rounds.body.stay he H s hk fun _ hb ↦ List.mem_append_right _ hb) s ((tabsAt_len (by omega)).trans h6).le hl.le fun _ hb ↦ List.mem_append_left _ hb
  refine ⟨h', h.run, ?_, h.words.stay s, s.word (os := [576]) (by decide) (by decide) h.triple, hr.1, hr.2.1, h14, hr.2.2.1, ?_, hr.2.2.2, s.word (os := [256]) (by decide) (by decide) h.claimHi, ?_, ?_, ?_⟩
  · rw [show (msgsAt c.a r i' d).2.1 ++ d.tables.drop i' = (msgsAt c.a r i d).2.1 ++ d.tables.drop i from e2]; exact hR
  · rw [e3]; exact ⟨low_stay h.sums.k s, low_stay h.sums.claim s, low_stay h.sums.waiting.1 s, s.word (os := [1272]) (by decide) (by decide) h.sums.waiting.2⟩
  · rw [e1]; exact h1
  · rw [e1]; exact low_stay h.quadratic s
  · rw [e1]; exact h0

/-- **All messages are summed.** -/
theorem MsgCut.all (he : Entry c) (h : MsgCut c r 6 σ' lines P d sp bytes pv m) : MsgsCut c r σ' lines P d sp bytes pv m := by
  have e := msgsAt_all (a := c.a) (r := r) (he.sizes h.words.lt.le h.run).1
  have hR := h.rounds
  have hd : d.tables.drop 6 = [] := List.drop_of_length_le (he.sizes h.words.lt.le h.run).1.le
  rw [hd, List.append_nil, e] at hR
  exact ⟨h.run, hR, h.words, h.triple, h.r11, e ▸ h.sums, h.r15, h.claimHi, e ▸ h.endpoint, e ▸ h.quadratic, e ▸ h.highs⟩

/-- **The head of the loop.** -/
theorem enter (he : Entry c) (hp : Placed tableCode k) (hS : 3952 ≤ c.S) :
    Stretch k 1331 (MsgCut c r i σ' lines P d sp bytes pv) fun st ↦ At k 2931 (MsgsCut c r σ' lines P d sp bytes pv) st ∨ At k 1334 (fun m ↦ MsgCut c r i σ' lines P d sp bytes pv m ∧ i < 6) st := by
  intro m h
  have H : HomeC c := he.home hS
  have R := h.rounds
  have hk := R.body.keptC H
  have hile := h.le
  let vs : List (BitVec 64) := [recOf P i, off P.tables (tableBytes * 6), off (reg c.m0 .rdx) (24 * varAt c.a r), BitVec.ofNat 64 (varAt c.a r)] ++ List.replicate 13 0#64 ++ sumGh c r i d ++ uppers m .mm0 ++ uppers m .mm1
  have hrs : headT.regions (gh c vs) = frameReg c.m0 :: [] := rfl
  have hmt : (P.tables, 6 * tableBytes) ∈ P.blocks c.a.n ++ pv.block 1 := Bind.tables_mem
  have hin := (own_live hk hmt).2.2.2.2.2
  simp only [tableBytes] at hin
  have hlt := P.tables.isLt
  have er : ∀ t ≤ 6, (recOf P t).toNat = P.tables.toNat + 224 * t := fun t ht ↦ toNat_add_ofNat _ _ (by simp only [tableBytes]; omega)
  refine table_walk (st := ⟨m, _⟩) H hk R.body.rbp hp wHead hrs trivial trivial rfl rfl ⟨h.r14, h.r12, h.r11, h.rsi, h.r15, trivial⟩ trivial trivial trivial
    (fun p hp ↦ mem_of_allOf (l := [(RegMm.mm0, eight (.var 39) (.var 40) 41), (.mm1, eight (.var 37) (.var 38) 47)]) (P := fun p : RegMm × List Sym ↦ VecOk (headT.envAt k (gh c vs) m) p.2 (m.zmms.get512 p.1)) ⟨vec_two h.highs rfl, vec_two h.endpoint rfl, trivial⟩ hp)
    (bs := []) rfl (by decide) ⟨trivial, trivial, trivial⟩ (Reaches.refl _) ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl _ k1 s1 ↦ ?_⟩, ⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl _ k1 s1 ↦ ?_⟩, trivial⟩
  all_goals
    have ec := hl.2.1.1
    have h1 := MsgCut.step he H h s1 k1 hile ⟨rfl, rfl, rfl⟩ (tmpl_reg hl (v := .var 19) (by decide +kernel)) ⟨tmpl_reg hl (v := .var 21) (by decide +kernel), tmpl_reg hl (v := .var 22) (by decide +kernel),
      tmpl_reg hl (v := .var 20) (by decide +kernel), tmpl_reg hl (v := .var 36) (by decide +kernel)⟩ (lanes_at hl.1 (q := .mm1) (a := (.var 37)) (b := (.var 38)) (by decide +kernel)) (lanes_at hl.1 (q := .mm0) (a := (.var 39)) (b := (.var 40)) (by decide +kernel))
  · change CmpOp.eq.apply .W64 (recOf P i) (recOf P 6) = true at ec
    rw [eq64, decide_eq_true_eq] at ec
    have e := congrArg BitVec.toNat ec
    rw [er i hile, er 6 le_rfl] at e
    obtain rfl : i = 6 := by omega
    exact .done _ (.inl (.inl ⟨hl.2.2, MsgCut.all he h1⟩))
  · change CmpOp.eq.apply .W64 (recOf P i) (recOf P 6) = false at ec
    rw [eq64, decide_eq_false_iff_not] at ec
    exact .done _ (.inl (.inr ⟨hl.2.2, h1, Nat.lt_of_le_of_ne hile fun e ↦ ec (by rw [e])⟩))

omit [Host] in
/-- An element in memory, as words from `p`. -/
theorem ea_words {d : DataMem} {p : BitVec 64} {o : Nat} {x : E} (h : ProverX64V3Clmul.Mle.EqEval.EAt d (off p o) x) :
    ByteWord d (p + BitVec.ofNat 64 o) 8 (F192.ofE x).c0 ∧ ByteWord d (p + BitVec.ofNat 64 (o + 8)) 8 (F192.ofE x).c1 ∧ ByteWord d (p + BitVec.ofNat 64 (o + 16)) 8 (F192.ofE x).c2 := by
  have e : ∀ j, off p o + BitVec.ofNat 64 j = p + BitVec.ofNat 64 (o + j) := fun j ↦ by rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact ⟨.of h.1 rfl, e 8 ▸ .of h.2.1 rfl, e 16 ▸ .of h.2.2 rfl⟩

omit [Host] in
/-- **The words of the message in a record**: what they are if there is one. -/
theorem next_words {d : DataMem} {p : BitVec 64} {o : Option (E × E)} (h : NextAt d p o) (hm : ∀ j < 224, (d.get? (p + BitVec.ofNat 64 j)).isSome) :
    ProverAsm.Runtime.WordAt d p 8 (tagOf o).toNat ∧ ∃ g : Nat → BitVec 64, (∀ j < 6, ByteWord d (p + BitVec.ofNat 64 (8 + 8 * j)) 8 (g j)) ∧
      ∀ x, o = some x → (g 0 = (F192.ofE x.1).c0 ∧ g 1 = (F192.ofE x.1).c1 ∧ g 2 = (F192.ofE x.1).c2) ∧ (g 3 = (F192.ofE x.2).c0 ∧ g 4 = (F192.ofE x.2).c1 ∧ g 5 = (F192.ofE x.2).c2) := by
  cases o with
  | none =>
    refine ⟨wordAt_of_usizeAt h, ?_⟩
    have hx : ∀ j : Nat, ∃ v, j < 6 → ByteWord d (p + BitVec.ofNat 64 (8 + 8 * j)) 8 v := fun j ↦ by
      by_cases hj : j < 6
      · obtain ⟨v, hv⟩ := word_self (d := d) (a := p + BitVec.ofNat 64 (8 + 8 * j)) fun t ht ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hm _ (by omega)
        exact ⟨v, fun _ ↦ hv⟩
      · exact ⟨0, fun h ↦ absurd h hj⟩
    obtain ⟨g, hg⟩ := Classical.axiomOfChoice hx
    exact ⟨g, fun j hj ↦ hg j hj, fun _ h ↦ by cases h⟩
  | some x =>
    obtain ⟨h0, h1, h2⟩ := h
    obtain ⟨a0, a1, a2⟩ := ea_words h1
    obtain ⟨b0, b1, b2⟩ := ea_words h2
    refine ⟨wordAt_of_usizeAt h0, fun j ↦ match j with
      | 0 => (F192.ofE x.1).c0 | 1 => (F192.ofE x.1).c1 | 2 => (F192.ofE x.1).c2 | 3 => (F192.ofE x.2).c0 | 4 => (F192.ofE x.2).c1 | _ => (F192.ofE x.2).c2, fun j hj ↦ ?_, fun y hy ↦ by cases hy; exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩⟩
    match j, hj with
    | 0, _ => exact a0
    | 1, _ => exact a1
    | 2, _ => exact a2
    | 3, _ => exact b0
    | 4, _ => exact b1
    | 5, _ => exact b2

omit [Host] in
theorem tag_test (o : Option (E × E)) : CmpOp.eq.apply .W8 (BinOp.and.apply .W8 ((UnOp.bytes 0 1).apply .W64 (tagOf o)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = o.isNone := by
  cases o with
  | none => decide
  | some _ => exact (by decide : CmpOp.eq.apply .W8 (BinOp.and.apply .W8 ((UnOp.bytes 0 1).apply .W64 1#64) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = false)

/-- **The round's coordinate** of the bus's point, as a region. -/
theorem zeta_seen (he : Entry c) (H : HomeC c) {own : List (BitVec 64 × Nat)} {f : Nat} (hk : KeptC c f σ' lines own m) (hr : r < c.a.n) :
    Seen c.S c.m0 m.dmem (off (reg c.m0 .rdx) (24 * varAt c.a r), 24) ∧ ProverX64V3Clmul.Mle.EqEval.EAt m.dmem (off (reg c.m0 .rdx) (24 * varAt c.a r)) (c.a.zeta.getD (varAt c.a r) 0) ∧
      ∀ b ∈ own, Apart b.1 b.2 (off (reg c.m0 .rdx) (24 * varAt c.a r)) 24 := by
  have hz0 : Statement.Bus.EsAt c.m0.dmem (reg c.m0 .rdx) c.a.zeta := he.pre.2.2.2.2.2.2.2.2.2.2.2.1
  have hzn : c.a.n ≤ c.a.zeta.length := he.pre.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hzl : varAt c.a r < c.a.zeta.length := by unfold varAt; omega
  have hzm : (reg c.m0 .rdx, 24 * c.a.zeta.length) ∈ inputs c ++ consts := List.mem_append_left _ (List.mem_append_left _ (.tail _ (.head _)))
  obtain ⟨z1, z2⟩ := he.ro_seen H hk hzm (by simp only; omega)
  have hw := z1.noWrap
  unfold NoWrap at hw
  simp only at hw
  have e : (off (reg c.m0 .rdx) (24 * varAt c.a r)).toNat = (reg c.m0 .rdx).toNat + 24 * varAt c.a r := toNat_add_ofNat _ _ (by omega)
  have hin : ∀ q, InRange (off (reg c.m0 .rdx) (24 * varAt c.a r)) 24 q → InRange (reg c.m0 .rdx) (24 * c.a.zeta.length) q := fun q hq ↦ by
    rw [inRange_iff (by rw [e]; omega), e] at hq
    exact (inRange_iff (by omega)).mpr (by omega)
  have s1 := z1.part (o := 24 * varAt c.a r) (k := 24) (by simp only; omega) (by decide)
  refine ⟨s1, ea_keep (Send.es_at hz0 (j := varAt c.a r) (x := c.a.zeta.getD (varAt c.a r) 0) ?_) (Same.of_range fun q hq ↦ z2 q (hin q hq)), fun b hb ↦ ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hzl]; rfl
  · exact ProverAsm.Runtime.Fragment.apart_of_disjoint (own_live hk hb).2.2.2.2.1 (by decide) (own_live hk hb).2.1 s1.noWrap fun q hq hq' ↦
      not_both_of_apart (he.ro_own H hk hzm (by simp only; omega) hb) z1.noWrap (own_live hk hb).2.1 (hin q hq') hq

omit [Host] in
theorem taken_some {x : E × E} (h : (tab d i).nextMessage = some x) : taken c.a r i d = (x, { tab d i with nextMessage := none }, 0) := by
  unfold taken Table.message
  rw [h]

/-- **In its first active round** a table has one variable more than the round leaves, and no state. -/
theorem first_round (he : Entry c) (hr : r < c.a.n) (h : transcriptRun (driverAt c.a r) c.a.ps.sponge = some (d, sp, bytes)) (hi : i < 6) (hx : (tab d i).nextMessage = none) (ha : varAt c.a r < (tab d i).tau) :
    (tab d i).tau = varAt c.a r + 1 ∧ (tab d i).state = none := by
  obtain ⟨st, hR⟩ := he.rel hr.le h
  have hT := hR.table i hi
  have hv : c.a.n - r = varAt c.a r + 1 := by unfold varAt; omega
  have hle : (tab d i).tau ≤ c.a.n - r := by
    refine Nat.le_of_not_lt fun hlt ↦ ?_
    obtain ⟨X, -, -, h3⟩ := hT.joined (hT.tau ▸ hlt) (by omega)
    rw [hx] at h3
    cases h3
  refine ⟨by omega, Bind.none_at hr.le h _ ?_ hle⟩
  rw [tab, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hR.length]; exact hi)]
  exact List.getElem_mem _

omit [Host] in
/-- A record whose message is taken. -/
theorem taken_record {rows : Nat} {d0 d1 : DataMem} {p slice : BitVec 64} {b : TableBufs} {T : Table} (h : TableAt d0 p b slice rows T) (hr : Same d0 d1 (off p 8) 216) (h0 : UsizeAt d1 p 0)
    (hb : ∀ x ∈ b.blocks, Same d0 d1 x.1 x.2) : TableAt d1 p b slice rows { T with nextMessage := none } := by
  have e : ∀ o n, 8 ≤ o → o + n ≤ 224 → Same d0 d1 (off p o) n := fun o n h1 h2 ↦ by
    have := hr.part (o - 8) n (by omega)
    rwa [off_off, show 8 + (o - 8) = o by omega] at this
  exact ⟨h0, h.form.keep (e 56 96 (by decide) (by decide)) hb, h.state.keep (e 152 24 (by decide) (by decide)) fun v hv ↦ same_filter hb (b := (v.1, 192 * v.2)) (List.mem_append_right _ (List.mem_map.mpr ⟨v, Option.mem_toList.mpr hv, rfl⟩)),
    ⟨usize_keep h.cols.1 (e 176 8 (by decide) (by decide)), usize_keep h.cols.2 (e 184 8 (by decide) (by decide))⟩, usize_keep h.tau (e 192 8 (by decide) (by decide)), ea_keep h.weight (e 200 24 (by decide) (by decide))⟩

/-- **The table's turn begins.** -/
theorem look (he : Entry c) (hp : Placed tableCode k) (hS : 3952 ≤ c.S) :
    Stretch k 1334 (fun m ↦ MsgCut c r i σ' lines P d sp bytes pv m ∧ i < 6) fun st ↦ At k 1331 (MsgCut c r (i + 1) σ' lines P d sp bytes pv) st ∨
      At k 1444 (Fresh c r i σ' lines P d sp bytes pv) st ∨ At k 1354 (Taken c r i σ' lines P d sp bytes pv) st := by
  rintro m ⟨h, hi⟩
  have H : HomeC c := he.home hS
  have h0 := h.turn he hi
  have hk := h.rounds.body.keptC H
  have en : P.blocks c.a.n ++ [] ++ pv.block 1 = P.blocks c.a.n ++ pv.block 1 := by rw [List.append_nil]
  have hr := h.words.lt
  have hn := he.small
  have hv : varAt c.a r < 56 := by unfold varAt; omega
  obtain ⟨h6, hl⟩ := he.sizes hr.le h.run
  have hd : i < d.tables.length := h6.symm ▸ hi
  obtain ⟨hT, hbl⟩ := h0.table
  have hT : TableAt m.dmem (recOf P i) (bufOf P i) (c.a.bufs.getD i default).slice (rowsAt c.a r) (tab d i) := (tabsAt_get (a := c.a) (r := r) hd) ▸ hT
  obtain ⟨s1, s2⟩ := h0.rec_seen H
  obtain ⟨z1, z2, z3⟩ := zeta_seen (r := r) he H hk hr
  have hmt : (P.tables, 6 * tableBytes) ∈ P.blocks c.a.n ++ pv.block 1 := Bind.tables_mem
  have hap : Apart (recOf P i) 224 (off (reg c.m0 .rdx) (24 * varAt c.a r)) 24 :=
    ProverAsm.Runtime.Fragment.apart_of_disjoint (by decide) (by decide) s1.noWrap z1.noWrap fun q hq hq' ↦ not_both_of_apart (z3 _ hmt) (own_live hk hmt).2.1 z1.noWrap (s2 q hq) hq'
  have t56 : (tab d i).tau < 56 := by
    obtain ⟨st, hR⟩ := he.rel hr.le h.run
    rw [(hR.table i hi).tau]
    show (c.a.ts.map (·.tau)).getD i 0 < 56
    have := he.pre.2.2.2.2.2.1
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega)]
    exact Nat.lt_of_le_of_lt (tau_le (List.getElem_mem _)) hn
  obtain ⟨w0, g, hg, hgx⟩ := next_words hT.next s1.map
  obtain ⟨y0, y1, y2⟩ := ea_words (p := off (reg c.m0 .rdx) (24 * varAt c.a r)) (o := 0) (by rw [off_off]; exact z2)
  let Zp := off (reg c.m0 .rdx) (24 * varAt c.a r)
  let z := c.a.zeta.getD (varAt c.a r) 0
  let V : BitVec 64 := BitVec.ofNat 64 (varAt c.a r)
  let U : BitVec 64 := BitVec.ofNat 64 (tab d i).tau
  let vs : List (BitVec 64) := [recOf P i, off P.tables (tableBytes * 6), Zp, V, U, tagOf (tab d i).nextMessage, g 0, g 1, g 2, g 3, g 4, g 5, (F192.ofE z).c0, (F192.ofE z).c1, (F192.ofE z).c2, P.eqr.1,
    BitVec.ofNat 64 d.eqr.size] ++ sumGh c r i d ++ uppers m .mm0 ++ uppers m .mm1
  have hrs : tabT.regions (gh c vs) = frameReg c.m0 :: [(recOf P i, 224), (Zp, 24)] := rfl
  have hV : V.toNat = varAt c.a r := ofNat_word (by omega)
  have hU : U.toNat = (tab d i).tau := ofNat_word (by omega)
  have cW : Bind.RegionsIn [(1, 224)] P i (P.blocks c.a.n ++ pv.block 1) (tabT.regions (gh c vs)) := fun p hp ↦ by
    rw [List.mem_singleton.mp hp]
    refine ⟨Nat.one_ne_zero, fun b n hb ↦ ?_⟩
    rw [hrs] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    exact ⟨Nat.le_refl _, fun q hq ↦ ⟨.inl hq, _, hmt, s2 q hq⟩⟩
  have p0 : ∀ a : BitVec 64, a + BitVec.ofInt 64 0 = a := add_ofInt_zero
  have hwr := s1.noWrap
  unfold NoWrap at hwr
  simp only [tableBytes] at hwr
  -- What the leaves that take the message leave of the record.
  have key : ∀ (st1 : MachineState) (S : SState) (L : List (Nat × Nat)), Match (tabT.envAt k (gh c vs) m) S st1.data → hasWord tabT S 1 0 (.lit 0) = true → KeptC c (depth c.m0) σ' lines (P.blocks c.a.n ++ pv.block 1) st1.data →
      Bind.Touch c L P pv i m st1.data → (∀ q, ¬ scratchRet c.m0 c.S q → (∀ p ∈ [(1, 0, 8)], ∀ b n, (tabT.regions (gh c vs))[p.1]? = some (b, n) → ¬ (b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2)) → st1.data.dmem.get? q = m.dmem.get? q) →
      turnClear L = true → clearAll L [1664, 1672] = true →
      Turn c r i [] ((tabsAt c.a r i d).set i { tab d i with nextMessage := none }) (msgsAt c.a r i d).2.2 (msgsAt c.a r i d).1.2 σ' lines P d sp bytes pv st1.data := by
    intro st1 S L hM hw k1 t1 same c1 c2
    have hreg : (tabT.regions (gh c vs))[1]? = some (recOf P i, 224) := by rw [hrs]; rfl
    have l0 := leaf_word hM hw hreg
    have hs : ∀ q, ¬ scratchRet c.m0 c.S q → ¬ InRange (recOf P i) tableBytes q → st1.data.dmem.get? q = m.dmem.get? q := fun q h1 h2 ↦ same q h1 fun p hp b n hb hx ↦ by
      rw [List.mem_singleton.mp hp] at hb hx
      rw [hreg] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      have hx : (recOf P i).toNat + 0 ≤ q.toNat ∧ q.toNat < (recOf P i).toNat + 8 := hx
      exact h2 ((inRange_iff hwr).mpr (by omega))
    have e := put_self hbl hi
    have := h0.touch (b := bufOf P i) (xb' := []) (σ'' := σ') (lines' := lines) he H t1.rbp t1.frame hs (by rw [e, en]; exact k1)
      (taken_record hT (Same.of_range fun q hq ↦ ?_) (usizeAt_of_wordAt (by rwa [show recOf P i + BitVec.ofNat 64 0 = recOf P i from BitVec.add_zero _] at l0) (by decide)) (h0.keep_bufs H hs)) c1 c2
    · rw [e] at this; exact this
    have e8 : (off (recOf P i) 8).toNat = (recOf P i).toNat + 8 := toNat_add_ofNat _ _ (by omega)
    rw [inRange_iff (by rw [e8]; omega), e8] at hq
    refine same q (s1.stack q ((inRange_iff hwr).mpr (by omega))) fun p hp b n hb hx ↦ ?_
    rw [List.mem_singleton.mp hp] at hb hx
    rw [hreg] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    have hx : (recOf P i).toNat + 0 ≤ q.toNat ∧ q.toNat < (recOf P i).toNat + 8 := hx
    omega
  refine Bind.bind_walk (st := ⟨m, _⟩) [(1, 224)] H rfl hk h.rounds.body.rbp hp wTab hrs ⟨s1, z1, trivial⟩ ⟨⟨.inr hap, trivial⟩, trivial, trivial⟩ cW rfl rfl
    ⟨h.r14.trans (p0 _).symm, h.r12, h.r11.trans (p0 _).symm, h.rsi, h.r15, trivial⟩
    ⟨frame_in H hrs (.of h.rounds.words1.eqr.2 rfl), frame_in H hrs (.ofNat h.rounds.eqr.1), .ofNat (wordAt_of_usizeAt hT.tau), ?_, hg 0 (by decide), hg 1 (by decide), hg 2 (by decide), hg 3 (by decide), hg 4 (by decide), hg 5 (by decide),
      y0, y1, y2, trivial⟩ trivial trivial
    (fun p hp ↦ mem_of_allOf (l := [(RegMm.mm0, eight (.var 39) (.var 40) 41), (.mm1, eight (.var 37) (.var 38) 47)]) (P := fun p : RegMm × List Sym ↦ VecOk (tabT.envAt k (gh c vs) m) p.2 (m.zmms.get512 p.1)) ⟨vec_two h.highs rfl, vec_two h.endpoint rfl, trivial⟩ hp)
    (frame_bounds H hrs (bs := [(384, 16), (480, 16)]) (by decide)) ⟨trivial, trivial, trivial, trivial⟩ (Reaches.refl _)
    ⟨⟨8, [], [], depth c.m0, by decide +kernel, by omega, fun st1 hl' _ k1 t1 same ↦ ?_⟩, ⟨8, [], [(1, 0, 8)], depth c.m0, by decide +kernel, by omega, fun st1 hl' _ k1 t1 same ↦ ?_⟩,
      ⟨8, [(224, 232), (384, 400), (480, 496)], [(1, 0, 8)], depth c.m0, by decide +kernel, by omega, fun st1 hl' _ k1 t1 same ↦ ?_⟩, trivial⟩
  · show ByteWord m.dmem (recOf P i + BitVec.ofNat 64 0) 8 _
    rw [show recOf P i + BitVec.ofNat 64 0 = recOf P i from BitVec.add_zero _]
    exact .of w0 rfl
  -- A waiting table.
  · have ec := hl'.2.1.1
    change (CmpOp.ult.apply .W64 U V || CmpOp.eq.apply .W64 U V) = true at ec
    rw [ult64, eq64, hU, hV, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at ec
    have hle : (tab d i).tau ≤ varAt c.a r := ec.elim Nat.le_of_lt fun e ↦ by rw [← hU, ← hV, e]
    have st : Stay c [] (P.blocks c.a.n ++ pv.block 1) m st1.data := Stay.quiet H hk t1.rbp t1.frame fun q hq ↦ same q hq fun _ h ↦ by cases h
    refine .done _ (.inl (.inl ⟨hl'.2.2, MsgCut.step he H h st k1 hi (msgsAt_wait hd hle) ((tmpl_reg hl' (v := .ptr 1 224) (by decide +kernel)).trans (rec_next P i))
      ⟨(tmpl_reg hl' (v := .ptr 2 0) (by decide +kernel)).trans (p0 _), tmpl_reg hl' (v := .var 22) (by decide +kernel), tmpl_reg hl' (v := .var 20) (by decide +kernel), tmpl_reg hl' (v := .var 36) (by decide +kernel)⟩
      (lanes_at hl'.1 (q := .mm1) (a := (.var 37)) (b := (.var 38)) (by decide +kernel)) (lanes_at hl'.1 (q := .mm0) (a := (.var 39)) (b := (.var 40)) (by decide +kernel))⟩))
  all_goals
    have ea := hl'.2.1.2.1
    have et := hl'.2.1.1
    change (CmpOp.ult.apply .W64 U V || CmpOp.eq.apply .W64 U V) = false at ea
    rw [ult64, eq64, hU, hV, Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not] at ea
    have hlt : varAt c.a r < (tab d i).tau := Nat.lt_of_le_of_ne (Nat.le_of_not_lt ea.1) fun e ↦ ea.2 (BitVec.eq_of_toNat_eq (by rw [hU, hV, e]))
  -- Its first active round.
  · change CmpOp.eq.apply .W8 (BinOp.and.apply .W8 ((UnOp.bytes 0 1).apply .W64 (tagOf (tab d i).nextMessage)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = true at et
    rw [tag_test, Option.isNone_iff_eq_none] at et
    have hq := key st1 _ [] hl'.1 (by decide +kernel) k1 t1 same (by decide) (by decide)
    have e1 : ({ tab d i with nextMessage := none } : Table) = tab d i := by rw [← et]
    have e2 : (tabsAt c.a r i d).set i (tab d i) = tabsAt c.a r i d := by
      have hli : i < (tabsAt c.a r i d).length := by rw [tabsAt_len hd.le]; exact hd
      rw [← tabsAt_get (a := c.a) (r := r) hd, ← List.getElem_eq_getD (h := hli), List.set_getElem_self]
    rw [e1, e2] at hq
    obtain ⟨f1, f2⟩ := first_round he hr h.run hi et hlt
    exact .done _ (.inl (.inr (.inl ⟨hl'.2.2, hq, f1, ⟨et, f2⟩, (tmpl_reg hl' (v := .ptr 1 0) (by decide +kernel)).trans (p0 _), (tmpl_reg hl' (v := .ptr 1 0) (by decide +kernel)).trans (p0 _),
      (tmpl_reg hl' (v := .ptr 1 224) (by decide +kernel)).trans (rec_next P i), tmpl_reg hl' (v := .var 20) (by decide +kernel), ⟨tmpl_reg hl' (v := .var 34) (by decide +kernel), tmpl_reg hl' (v := .var 35) (by decide +kernel)⟩,
      ⟨lanes_at hl'.1 (q := .mm2) (a := (.var 31)) (b := (.var 32)) (by decide +kernel), tmpl_reg hl' (v := .var 32) (by decide +kernel), tmpl_reg hl' (v := .var 33) (by decide +kernel)⟩, tmpl_reg hl' (v := .var 36) (by decide +kernel),
      lanes_at hl'.1 (q := .mm1) (a := (.var 37)) (b := (.var 38)) (by decide +kernel), lanes_at hl'.1 (q := .mm0) (a := (.var 39)) (b := (.var 40)) (by decide +kernel)⟩)))
  -- The message is there.
  · change CmpOp.eq.apply .W8 (BinOp.and.apply .W8 ((UnOp.bytes 0 1).apply .W64 (tagOf (tab d i).nextMessage)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = false at et
    rw [tag_test, ← Bool.not_eq_true, Option.isNone_iff_eq_none] at et
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp et
    have hq := key st1 _ [(224, 232), (384, 400), (480, 496)] hl'.1 (by decide +kernel) k1 t1 same (by decide) (by decide)
    have ex := taken_some (c := c) (r := r) hx
    obtain ⟨⟨a0, a1, a2⟩, b0, b1, b2⟩ := hgx x hx
    have tw := fun {o v} (hx : hasWord tabT wTab.S2 0 (o + 8) v = true) ↦ tmpl_word H hrs hl' (o := o) (v := v) hx
    have g8 : ∀ o, tf c.m0 o + 8#64 = tf c.m0 (o + 8) := fun o ↦ (gf_add c.m0 o 8).symm
    refine .done _ (.inl (.inr (.inr ⟨hl'.2.2, ?_, hlt, ⟨tw (o := 224) (v := .var 36) (by decide +kernel), ⟨tw (o := 384) (v := .var 37) (by decide +kernel), ?_⟩, tw (o := 480) (v := .var 39) (by decide +kernel), tw (o := 488) (v := .var 40) (by decide +kernel)⟩,
      (tmpl_reg hl' (v := .ptr 1 0) (by decide +kernel)).trans (p0 _), (tmpl_reg hl' (v := .ptr 1 224) (by decide +kernel)).trans (rec_next P i), tmpl_reg hl' (v := .var 20) (by decide +kernel), ?_, ?_⟩)))
    · rw [ex, add_zero]; exact hq
    · rw [g8]; exact tw (o := 392) (v := .var 38) (by decide +kernel)
    · rw [ex]
      have v0 := lanes_at hl'.1 (q := .mm0) (a := (.var 25)) (b := (.var 26)) (by decide +kernel)
      exact ⟨⟨v0.1.trans a0, v0.2.trans a1⟩, (tmpl_reg hl' (v := .var 27) (by decide +kernel)).trans a2⟩
    · rw [ex]
      have v0 := lanes_at hl'.1 (q := .mm13) (a := (.var 28)) (b := (.var 29)) (by decide +kernel)
      exact ⟨⟨v0.1.trans b0, v0.2.trans b1⟩, (tmpl_reg hl' (v := .var 30) (by decide +kernel)).trans b2⟩

omit [Host] in
theorem taken_weight (e : Array E) (m : Nat) (z : E) (T : Table) : (T.message e m z 0).2.1.weight = T.weight := by
  unfold Table.message
  split <;> rfl

/-- **The message goes to the sum**, and the turn is over. -/
theorem weigh (he : Entry c) (hp : Placed tableCode k) (hS : 3952 ≤ c.S) : Stretch k 1354 (Taken c r i σ' lines P d sp bytes pv) (At k 1331 (MsgCut c r (i + 1) σ' lines P d sp bytes pv)) := by
  intro m h
  have H : HomeC c := he.home hS
  have h0 := h.turn
  have en : P.blocks c.a.n ++ [] ++ pv.block 1 = P.blocks c.a.n ++ pv.block 1 := by rw [List.append_nil]
  have hk := h0.keptC H
  rw [en] at hk
  have hi := h0.lt
  have hr := h0.words.lt
  have hn := he.small
  have hv : varAt c.a r < 56 := by unfold varAt; omega
  obtain ⟨h6, hl⟩ := he.sizes hr.le h0.run
  have hd : i < d.tables.length := h6.symm ▸ hi
  have hli : i < (tabsAt c.a r i d).length := by rw [tabsAt_len hd.le]; exact hd
  have hT : TableAt m.dmem (recOf P i) (bufOf P i) (c.a.bufs.getD i default).slice (rowsAt c.a r) (taken c.a r i d).2.1 := by
    have e : ((tabsAt c.a r i d).set i (taken c.a r i d).2.1).getD i default = (taken c.a r i d).2.1 := by rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hli]; rfl
    exact e ▸ h0.table.1
  have W0 : ProverX64V3Clmul.Mle.EqEval.EAt m.dmem (off (recOf P i) 200) (tab d i).weight := (taken_weight _ _ _ _) ▸ hT.weight
  obtain ⟨y0, y1, y2⟩ := ea_words W0
  obtain ⟨s1, s2⟩ := h0.rec_seen H
  obtain ⟨n1, ⟨n2, n3⟩, n4⟩ := Eval.nib_word he H hk
  have g8 : ∀ o, tf c.m0 o + 8#64 = tf c.m0 (o + 8) := fun o ↦ (gf_add c.m0 o 8).symm
  have w392 : ProverAsm.Runtime.WordAt m.dmem (gf c.m0 392) 8 _ := (g8 384) ▸ h.saved.endpoint.2
  have w1672 : ProverAsm.Runtime.WordAt m.dmem (gf c.m0 1672) 8 _ := (g8 1664) ▸ h0.quadratic.2
  let w := (tab d i).weight
  let x := (taken c.a r i d).1
  let V : BitVec 64 := BitVec.ofNat 64 (varAt c.a r)
  let Zp := off (reg c.m0 .rdx) (24 * varAt c.a r)
  let q0 := (msgsAt c.a r i d).1.2
  let vs : List (BitVec 64) := [recOf P i, off P.tables (tableBytes * 6), addrOf ".LCPI336_5", V, Zp, 0, (F192.ofE x.1).c0, (F192.ofE x.1).c1, (F192.ofE x.1).c2, (F192.ofE x.2).c0, (F192.ofE x.2).c1, (F192.ofE x.2).c2,
    (F192.ofE w).c0, (F192.ofE w).c1, (F192.ofE w).c2, 0, 0] ++ sumGh c r i d ++ [(F192.ofE q0).c0, (F192.ofE q0).c1] ++ uppers m .mm0 ++ uppers m .mm13
  have hrs : takenT.regions (gh c vs) = frameReg c.m0 :: [(recOf P i, 224), (addrOf ".LCPI336_5", 16)] := rfl
  have hV : V.toNat = varAt c.a r := ofNat_word (by omega)
  refine table_walk_of (st := ⟨m, _⟩) H hk h0.body.rbp hp wTaken hrs ⟨s1, n1, trivial⟩ ⟨⟨.inl (by decide), trivial⟩, trivial, trivial⟩ rfl rfl
    ⟨h.r14.trans (rec_next P i).symm, h.r12, h.rbx.trans (add_ofInt_zero _).symm, h.endpoint.2, h.quadratic.2, trivial⟩
    ⟨frame_in H hrs (.ofNat h0.words.var.1), frame_in H hrs (.of h0.words.zetaM rfl), frame_in H hrs (.of h.saved.k rfl), frame_in H hrs (.of h.saved.endpoint.1 rfl), frame_in H hrs (.of w392 rfl),
      frame_in H hrs (.of h.saved.highs.1 rfl), frame_in H hrs (.of h.saved.highs.2 rfl), frame_in H hrs (.of h0.quadratic.1 rfl), frame_in H hrs (.of w1672 rfl), y0, y1, y2, n2, n3, trivial⟩
    ⟨rfl, trivial⟩ trivial
    (fun p hp ↦ mem_of_allOf (l := [(RegMm.mm0, eight (.var 25) (.var 26) 43), (.mm13, eight (.var 28) (.var 29) 49)]) (P := fun p : RegMm × List Sym ↦ VecOk (takenT.envAt k (gh c vs) m) p.2 (m.zmms.get512 p.1)) ⟨vec_two h.endpoint.1 rfl, vec_two h.quadratic.1 rfl, trivial⟩ hp)
    (fun p hp ↦ ?_) ⟨trivial, trivial⟩ (Reaches.refl _) ⟨⟨8, [(1664, 1680)], depth c.m0, by decide +kernel, by omega, fun st1 hl' _ k1 s ↦ ?_⟩, trivial⟩
  · rcases List.mem_append.mp hp with hp | hp
    · exact frame_bounds H hrs (bs := [(384, 16), (480, 16), (1664, 16)]) (by decide) p hp
    rw [List.mem_singleton.mp hp]
    show ((addrOf ".LCPI336_5" + BitVec.ofInt 64 0) &&& 15#64).toNat < 1
    rw [add_ofInt_zero, BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  obtain ⟨t1, t2, t3, t4⟩ := taken_sums
  obtain ⟨m1, m2, m3, m4⟩ := msgsAt_act (r := r) hd h.active
  have tw := fun {o v} (hx : hasWord takenT wTaken.S0 0 (o + 8) v = true) ↦ tmpl_word H hrs hl' (o := o) (v := v) hx
  have X := fun (a b : Sym) ↦ eval_xr (takenT.envAt k (gh c vs) m) a b
  obtain ⟨e0, e1, e2⟩ := eval_acc (takenT.envAt k (gh c vs) m) (a := .var 31) (b := .var 32) (c := .var 33) (x := .var 25) (y := .var 26) (z := .var 27) (s0 := .var 37) (s1 := .var 38) (s2 := .var 39) (p := w) (q := x.1)
    (t := (msgsAt c.a r i d).1.1) rfl rfl rfl rfl rfl rfl (X (.var 25) (.var 26)) (X (.var 26) (.var 27)) (X (.var 25) (.var 27)) rfl rfl rfl
  obtain ⟨u0, u1, u2⟩ := eval_acc (takenT.envAt k (gh c vs) m) (a := .var 31) (b := .var 32) (c := .var 33) (x := .var 28) (y := .var 29) (z := .var 30) (s0 := .var 41) (s1 := .var 42) (s2 := .var 40) (p := w) (q := x.2)
    (t := q0) rfl rfl rfl rfl rfl rfl (X (.var 28) (.var 29)) (X (.var 29) (.var 30)) (X (.var 28) (.var 30)) rfl rfl rfl
  have v1 := lanes_at hl'.1 t3
  have v0 := lanes_at hl'.1 t4
  have hq : LowAt st1.data.dmem (tf c.m0 1664) (msgsAt c.a r (i + 1) d).1.2 := by
    rw [m2]
    have a1 := tw (o := 1664) t1
    have a2 := tw (o := 1672) t2
    rw [u0] at a1
    rw [u1] at a2
    exact ⟨a1, by rw [g8]; exact a2⟩
  have hs := h0.base (ts' := tabsAt c.a r (i + 1) d) (xb' := []) he H s rfl ((tabsAt_len (by omega)).trans h6) (by rw [en]; exact k1)
    (fun b hb ↦ (List.mem_append.mp hb).elim (fun hb ↦ List.mem_append_left _ (List.mem_append_right _ hb)) (List.mem_append_right _))
    (by rw [m3]; exact tables_stay h0.tables h0.six.le s fun b hb ↦ List.mem_append_left _ (List.mem_append_left _ hb)) hq (by decide)
  refine .done _ (.inl ⟨hl'.2.2, hi, hs.run, ⟨List.append_nil (P.blocks c.a.n) ▸ hs.body, hs.words0, hs.words1, hs.words2, hs.tables, hs.eqr, hs.chi⟩, hs.words, hs.triple, tmpl_reg hl' (v := .var 23) (by decide +kernel),
    tmpl_reg hl' (v := .var 22) (by decide +kernel), (tmpl_reg hl' (v := .ptr 1 224) (by decide +kernel)).trans (rec_next P i), tmpl_reg hl' (v := .var 20) (by decide +kernel), m4 ▸ hs.sums, tmpl_reg hl' (v := .var 36) (by decide +kernel),
    hs.claimHi, ?_, hs.quadratic, ?_⟩)
  · rw [m1]
    rw [(eval_a01 _ _ _ _ _ _ _ _ _ _).1, (eval_a01 _ _ _ _ _ _ _ _ _ _).2, e0, e1] at v1
    exact v1
  · rw [m1, m2]
    rw [e2, u2] at v0
    exact v0

end

#guard_axioms enter
#guard_axioms look
#guard_axioms weigh

end ProverAsm.Bus.X64.Table.Prove.Msg
