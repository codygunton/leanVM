module

public import ProverAsm.Bus.X64.Table.Prove.Msg.Grps
import ProverAsm.Bus.X64.Table.Prove.Msg.MeetWalks
import all ProverAsm.Bus.X64.Table.Prove.Msg.MeetWalks
import ProverAsm.Bus.X64.Table.Prove.Msg.HeldWalk
import ProverAsm.Bus.X64.Table.Prove.DropVec
import ProverAsm.Bus.X64.Table.Prove.Eval.Proof
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# A table's first active round: where the small and the large path meet (2017 to 1354)

- `got`: what `expand` gives for table `i`. `MsgW`: the message in the frame and in the registers.
- `Meet`: the state is in its buffer `v`, the message is there, all else is freed (2024); `Lined`: but for the linear part (2017).
- `lin_free`, `record`, `mix`: the linear part is freed; the state goes into the table's record; the table's part of the waiting sum.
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

open ProverAsm.Bus.X64.Table (SplatsAt)
open ProverAsm.Contract.Bus.Callees (X8At)

set_option Elab.async false

@[expose] public section

/-- What `expand` gives for table `i`: its state, the endpoints at zero and at one, the quadratic coefficient. -/
abbrev got (c : TCall) (r i : Nat) (d : Driver) : State × E × E × E := expand (tab d i).form (tab d i).cols d.eqr (2 ^ varAt c.a r)

/-- The vectors of table `i`'s new state. -/
abbrev newVecs (c : TCall) (r i : Nat) (d : Driver) : Nat := stateVecs (tab d i).form.width (rowsAt c.a r)

/-- **The message of `expand`**: the endpoint `a` at zero with its high limb at 32, the endpoint `b` at one with its high limb at 40, the quadratic coefficient `q` in XMM13 and R15. -/
structure MsgW (c : TCall) (a b q : E) (m : MachineData) : Prop where
  zero : LowAt m.dmem (tf c.m0 352) a ∧ FW c m 32 (F192.ofE a).c2.toNat
  one : LowAt m.dmem (tf c.m0 320) b ∧ FW c m 40 (F192.ofE b).c2.toNat
  quadratic : Mm m .mm13 (F192.ofE q).c0 (F192.ofE q).c1 ∧ reg m .r15 = (F192.ofE q).c2

/-- **The state is built**, in the buffer `v`, and its message; the thread holds `xb` besides. -/
structure Made2 [Host] (c : TCall) (r i : Nat) (v : BitVec 64) (xb : List (BitVec 64 × Nat)) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge) (bytes : List UInt8)
    (pv : VecHdr) (m : MachineData) : Prop where
  act : Act c r i (xb ++ [(v, 192 * newVecs c r i d)]) σ' lines P d sp bytes pv m
  record : FW c m 1256 (recOf P i).toNat
  vec : FW c m 432 (newVecs c r i d) ∧ FW c m 528 v.toNat
  align : v.toNat % 64 = 0
  state : ∀ j < newVecs c r i d, X8At m.dmem (off v (192 * j)) ((got c r i d).1 j)
  msg : MsgW c (got c r i d).2.1 (got c r i d).2.2.1 (got c r i d).2.2.2 m

/-- **The two paths meet** (2024): all else that the round built is freed. -/
abbrev Meet [Host] (c : TCall) (r i : Nat) (v : BitVec 64) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop :=
  Made2 c r i v [] σ' lines P d sp bytes pv m

/-- **The linear part is still there** (2017), in the buffer `q`. -/
structure Lined [Host] (c : TCall) (r i : Nat) (v q : BitVec 64) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop where
  made : Made2 c r i v (someBlock q (256 * (tab d i).form.lin.length)) σ' lines P d sp bytes pv m
  buf : FW c m 960 q.toNat
  pos : 0 < (tab d i).form.lin.length

/-- The blocks of table `i` with its new state. -/
abbrev joined (c : TCall) (r i : Nat) (v : BitVec 64) (P : Ptrs) (d : Driver) : TableBufs := { bufOf P i with state := some (v, newVecs c r i d) }

/-- **The state is in the record** (2038). -/
structure Stored [Host] (c : TCall) (r i : Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop where
  turn : Turn c r i [] ((tabsAt c.a r i d).set i (taken c.a r i d).2.1) (msgsAt c.a r i d).2.2 (msgsAt c.a r i d).1.2 σ' lines P d sp bytes pv m
  tau : (tab d i).tau = varAt c.a r + 1
  none : (tab d i).nextMessage = none
  saved : Saved c r i d m
  coord : FW c m 2480 (F192.ofE (c.a.zeta.getD (varAt c.a r) 0)).c0.toNat ∧ FW c m 2488 (F192.ofE (c.a.zeta.getD (varAt c.a r) 0)).c1.toNat ∧ FW c m 1120 (F192.ofE (c.a.zeta.getD (varAt c.a r) 0)).c1.toNat ∧
    FW c m 1312 (F192.ofE (c.a.zeta.getD (varAt c.a r) 0)).c2.toNat
  rbx : reg m .rbx = recOf P i
  r14 : reg m .r14 = recOf P (i + 1)
  r12 : reg m .r12 = off P.tables (tableBytes * 6)
  msg : MsgW c (got c r i d).2.1 (got c r i d).2.2.1 (got c r i d).2.2.2 m

end

public section

section
variable [Host] {c : TCall} {k r i : Nat} {v q : BitVec 64} {xb xb' : List (BitVec 64 × Nat)} {σ' σ'' : RtState} {lines lines' : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {sp : Sponge}
  {bytes : List UInt8} {pv : VecHdr} {m m' : MachineData} {L : List (Nat × Nat)} {bs : List (BitVec 64 × Nat)}

omit [Host] in
theorem MsgW.stay {a b q : E} (h : MsgW c a b q m) (s : Stay c L bs m m') (h13 : Mm m' .mm13 (F192.ofE q).c0 (F192.ofE q).c1) (h15 : reg m' .r15 = reg m .r15) (hc : clearAll L [352, 360, 32, 320, 328, 40] = true := by decide) :
    MsgW c a b q m' := by
  have g8 : ∀ o, tf c.m0 o + 8#64 = tf c.m0 (o + 8) := fun o ↦ (gf_add c.m0 o 8).symm
  have w := fun {o v : Nat} (ho : o ∈ [352, 360, 32, 320, 328, 40]) (hw : FW c m o v) ↦ s.word hc ho hw
  obtain ⟨⟨⟨a0, a1⟩, a2⟩, ⟨⟨b0, b1⟩, b2⟩, -, c2⟩ := h
  rw [g8] at a1 b1
  exact ⟨⟨⟨w (by decide) a0, by rw [g8]; exact w (by decide) a1⟩, w (by decide) a2⟩, ⟨⟨w (by decide) b0, by rw [g8]; exact w (by decide) b1⟩, w (by decide) b2⟩, h13, h15.trans c2⟩

/-- **Across a step** that leaves the state, the frame's words and the registers; the blocks besides may change. -/
theorem Made2.stay (he : Entry c) (H : HomeC c) (h : Made2 c r i v xb σ' lines P d sp bytes pv m) (s : Stay c L bs m m') (hk : KeptC c (depth c.m0) σ'' lines' (P.blocks c.a.n ++ (xb' ++ [(v, 192 * newVecs c r i d)]) ++ pv.block 1) m')
    (hb : ∀ b ∈ P.blocks c.a.n ++ [(v, 192 * newVecs c r i d)] ++ pv.block 1, b ∈ bs) (h14 : reg m' .r14 = reg m .r14) (h12 : reg m' .r12 = reg m .r12) (h15 : reg m' .r15 = reg m .r15)
    (h13 : Mm m' .mm13 (F192.ofE (got c r i d).2.2.2).c0 (F192.ofE (got c r i d).2.2.2).c1)
    (hc : (turnClear L && clearAll L [1664, 1672] && clearAll L [224, 384, 392, 480, 488] && clearAll L [2480, 2488, 1120, 1312]) = true := by decide) (hc' : clearAll L [1256, 432, 528] = true := by decide)
    (hm : clearAll L [352, 360, 32, 320, 328, 40] = true := by decide) : Made2 c r i v xb' σ'' lines' P d sp bytes pv m' :=
  ⟨h.act.stay he H s hk (fun b hx ↦ hb b ((List.mem_append.mp hx).elim (fun hx ↦ List.mem_append_left _ (List.mem_append_left _ hx)) (List.mem_append_right _))) h14 h12 hc, s.word hc' (by decide) h.record,
    ⟨s.word hc' (by decide) h.vec.1, s.word hc' (by decide) h.vec.2⟩, h.align, fun j hj ↦ x8_keep (h.state j hj) (Same.part (n := 192 * newVecs c r i d)
      (s.blocks.same (hb _ (List.mem_append_left _ (List.mem_append_right _ (.head _)))) le_rfl) _ _ (by omega)), h.msg.stay s h13 h15 hm⟩

/-- **`free`** of a held block, the others in any order; the registers that a callee saves are as before. -/
theorem free_regs {Sr : Nat} {own rest : List (BitVec 64 × Nat)} {s0 st : MachineState} {R : MachineState → Prop} (H : HomeC c) (hfree : FreeSpec c.rt Sr) (hSr : Sr + 3840 + 112 ≤ c.S)
    (h : KeptC c (depth c.m0 + 8) σ' lines own st.data) {b : BitVec 64 × Nat} (hperm : own.Perm (b :: rest)) (hpc : st.pc = Kraken.label! "free") (hdi : reg st.data .rdi = b.1) (hr : Reaches s0 st)
    (cont : ∀ st' σ'', KeptC c (depth c.m0) σ'' lines rest st'.data → Stay c [] rest st.data st'.data → st'.pc = retOf st.data → Reaches s0 st' → (∀ q, calleeSaved q = true → reg st'.data q = reg st.data q) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hn := List.nodup_cons.mp (hperm.nodup_iff.mp (own_nodup h))
  have hs : ∀ x ∈ rest, x ∈ own.filter (· ∉ [b]) := fun x hx ↦ List.mem_filter.mpr ⟨hperm.mem_iff.mpr (.tail _ hx), by simpa using fun e : x = b ↦ hn.1 (e ▸ hx)⟩
  exact free_step H hfree hSr h (hperm.mem_iff.mpr (.head _)) hpc hdi hr fun st' σ'' hk ha ↦ cont st' σ'' (hk.sub hs hn.2) ((Stay.after ha).sub hs) ha.pc ha.reach ha.regs

/-- **The linear part is freed.** -/
theorem lin_free {Sr : Nat} (he : Entry c) (hp : Placed tableCode k) (hfree : FreeSpec c.rt Sr) (hSr : Sr + 3840 + 112 ≤ c.S) :
    Stretch k 2017 (Lined c r i v q σ' lines P d sp bytes pv) (At k 2024 fun m ↦ ∃ σ'', Meet c r i v σ'' lines P d sp bytes pv m) := by
  intro m h
  have H : HomeC c := he.home (by omega)
  have hk := h.made.act.turn.keptC H
  have hsy : "free" ∈ runtimeSyms := by decide +kernel
  have hpos := h.pos
  let u := (F192.ofE (got c r i d).2.2.2)
  let vs : List (BitVec 64) := [gotAddr "free", q, 0, 0, 0, 0, 0, 0, 0, u.c0, u.c1] ++ List.replicate 19 0 ++ uppers m .mm13
  have hrs : linFreeT.regions (gh c vs) = frameReg c.m0 :: [(gotAddr "free", 8)] := rfl
  let rest := P.blocks c.a.n ++ [(v, 192 * newVecs c r i d)] ++ pv.block 1
  have hperm : (P.blocks c.a.n ++ (someBlock q (256 * (tab d i).form.lin.length) ++ [(v, 192 * newVecs c r i d)]) ++ pv.block 1).Perm ((q, 256 * (tab d i).form.lin.length) :: rest) := by
    rw [show someBlock q (256 * (tab d i).form.lin.length) = [(q, 256 * (tab d i).form.lin.length)] from ite_eq_right (by omega), List.append_assoc, List.append_assoc]
    simp only [rest, List.append_assoc]
    exact List.perm_middle
  refine table_walk (st := ⟨m, _⟩) H hk h.made.act.turn.body.rbp hp wLinFree hrs ⟨got_seen H hk hsy, trivial⟩ ⟨trivial, trivial⟩ rfl rfl trivial ⟨frame_in H hrs (.of h.buf rfl), ?_, trivial⟩ ⟨rfl, trivial⟩ trivial
    (fun p hp ↦ mem_of_allOf (l := [(RegMm.mm13, eight (.var 28) (.var 29) 49)]) (P := fun p : RegMm × List Sym ↦ VecOk (linFreeT.envAt k (gh c vs) m) p.2 (m.zmms.get512 p.1)) ⟨vec_two h.made.msg.quadratic.1 rfl, trivial⟩ hp)
    (bs := [(96, 16)]) rfl rfl ⟨rfl, trivial⟩ (Reaches.refl _) ⟨⟨0, [(96, 112)], depth c.m0 + 8, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, trivial⟩
  · show ByteWord m.dmem (gotAddr "free" + BitVec.ofNat 64 0) 8 _
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact got_label hk hsy
  have rg := fun {q v} (hx : SState.reg _ q = some v) ↦ tmpl_reg hl1 hx
  have tw := fun {o v} (hx : hasWord linFreeT _ 0 (o + 8) v = true) ↦ tmpl_word H hrs hl1 (o := o) (v := v) hx
  refine free_regs H hfree hSr k1 hperm hl1.2.2.1 (rg (q := .rdi) (v := .var 20) (by decide +kernel)) r1 fun st2 σ2 k2 s2 p2 r2 s2r ↦ ?_
  have s12 := s1.trans s2 fun b hb ↦ hperm.mem_iff.mpr (.tail _ hb)
  let vs2 : List (BitVec 64) := [0, 0, 0, 0, 0, 0, 0, 0, 0, u.c0, u.c1]
  have hrs2 : linFreedT.regions (gh c vs2) = frameReg c.m0 :: [] := rfl
  refine table_walk H k2 (s12.rbp.trans h.made.act.turn.body.rbp) hp wLinFreed hrs2 trivial trivial (p2.trans hl1.2.2.2) rfl trivial
    ⟨frame_in H hrs2 (.of (s2.word (os := [96]) (by decide) (by decide) (tw (o := 96) (v := .var 28) (by decide +kernel))) rfl), frame_in H hrs2 (.of (s2.word (os := [104]) (by decide) (by decide) (tw (o := 104) (v := .var 29) (by decide +kernel))) rfl), trivial⟩
    trivial trivial (fun _ h ↦ by cases h) (bs := [(96, 16)]) rfl rfl ⟨trivial, trivial⟩ r2 ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st3 hl3 r3 k3 s3 ↦ ?_⟩, trivial⟩
  have s13 := s12.trans s3 fun _ h ↦ h
  have rr : ∀ q, calleeSaved q = true → SState.reg _ q = some (.reg q) → SState.reg _ q = some (.reg q) → reg st3.data q = reg m q := fun q hc h1 h2 ↦ ((tmpl_reg hl3 h1).trans (s2r q hc)).trans (tmpl_reg hl1 h2)
  exact .done _ (.inl ⟨hl3.2.2, σ2, h.made.stay he H s13 k3 (fun _ h ↦ h) (rr .r14 rfl (by decide +kernel) (by decide +kernel)) (rr .r12 rfl (by decide +kernel) (by decide +kernel)) (rr .r15 rfl (by decide +kernel) (by decide +kernel))
    (lanes_at hl3.1 (q := .mm13) (a := .var 28) (b := .var 29) (by decide +kernel))⟩)

/-! ## The record -/

omit [Host] in
/-- **A table's first message**: what `expand` gives. -/
theorem taken_new (hn : (tab d i).nextMessage = none) : taken c.a r i d = ((if c.a.zeta.getD (varAt c.a r) 0 = 0 then (got c r i d).2.2.1 else (got c r i d).2.1, (got c r i d).2.2.2), { tab d i with state := some (got c r i d).1 },
    (1 + c.a.zeta.getD (varAt c.a r) 0) * (got c r i d).2.1 + c.a.zeta.getD (varAt c.a r) 0 * (got c r i d).2.2.1) := by
  unfold taken Table.message got
  generalize expand (tab d i).form (tab d i).cols d.eqr (2 ^ varAt c.a r) = x
  obtain ⟨X, a, b, q⟩ := x
  split
  · rename_i h
    rw [hn] at h
    cases h
  · simp only [zero_add]

omit [Host] in
/-- A table with a state in its blocks. -/
theorem blocks_state {b : TableBufs} (hb : b.state = none) {w : BitVec 64 × Nat} (h0 : 0 < w.2) : ({ b with state := some w } : TableBufs).blocks = b.blocks ++ [(w.1, 192 * w.2)] := by
  unfold TableBufs.blocks
  simp only [hb, Option.toList_none, Option.toList_some, List.map_nil, List.map_cons, List.append_nil, List.filter_append]
  rw [show List.filter (fun r : BitVec 64 × Nat ↦ decide (0 < r.2)) [(w.1, 192 * w.2)] = [(w.1, 192 * w.2)] from List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; omega)]

omit [Host] in
/-- The blocks when table `i` gets one more. -/
theorem put_perm {n : Nat} {b : TableBufs} {x : BitVec 64 × Nat} (hi : i < P.bufs.length) (hb : b.blocks = (bufOf P i).blocks ++ [x]) (rest : List (BitVec 64 × Nat)) :
    ((Ptrs.put P i b).blocks n ++ [] ++ rest).Perm (P.blocks n ++ [x] ++ rest) := by
  have e1 : P.bufs = P.bufs.take i ++ bufOf P i :: P.bufs.drop (i + 1) := by
    unfold bufOf
    rw [← List.getElem_eq_getD (h := hi), ← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have e2 : P.bufs.set i b = P.bufs.take i ++ b :: P.bufs.drop (i + 1) := by rw [List.set_eq_take_append_cons_drop, ite_eq_left hi]
  have f1 : P.bufs.flatMap TableBufs.blocks = (P.bufs.take i).flatMap TableBufs.blocks ++ ((bufOf P i).blocks ++ (P.bufs.drop (i + 1)).flatMap TableBufs.blocks) := by
    conv_lhs => rw [e1]
    rw [List.flatMap_append, List.flatMap_cons]
  have f2 : (P.bufs.set i b).flatMap TableBufs.blocks = (P.bufs.take i).flatMap TableBufs.blocks ++ ((bufOf P i).blocks ++ [x] ++ (P.bufs.drop (i + 1)).flatMap TableBufs.blocks) := by
    rw [e2, List.flatMap_append, List.flatMap_cons, hb]
  rw [List.append_nil]
  refine List.Perm.append_right _ ?_
  show ((P.tables, 6 * tableBytes) :: (P.bufs.set i b).flatMap TableBufs.blocks ++ _).Perm ((P.tables, 6 * tableBytes) :: P.bufs.flatMap TableBufs.blocks ++ _ ++ [x])
  rw [f1, f2]
  generalize (P.bufs.take i).flatMap TableBufs.blocks = A
  generalize (P.bufs.drop (i + 1)).flatMap TableBufs.blocks = B
  refine List.perm_iff_count.mpr fun y ↦ ?_
  simp only [List.count_append, List.count_cons, List.count_nil]
  omega

/-- **The state goes into the record.** -/
theorem record (he : Entry c) (hp : Placed tableCode k) (hS : 3952 ≤ c.S) : Stretch k 2024 (Meet c r i v σ' lines P d sp bytes pv) (At k 2038 (Stored c r i σ' lines (Ptrs.put P i (joined c r i v P d)) d sp bytes pv)) := by
  intro m h
  have H : HomeC c := he.home hS
  have h0 := h.act.turn
  have hk := h0.keptC H
  have hi := h0.lt
  have h6 := (he.sizes h0.words.lt.le h0.run).1
  obtain ⟨hT, hbl⟩ := h0.table
  have eT : (tabsAt c.a r i d).getD i default = tab d i := tabsAt_get (h6.symm ▸ hi)
  rw [eT] at hT
  obtain ⟨s1, s2⟩ := h0.rec_seen H
  have hwr := s1.noWrap
  unfold NoWrap at hwr
  simp only [tableBytes] at hwr
  have hst0 : (bufOf P i).state = none ∧ UsizeAt m.dmem (off (recOf P i) 152) (2 ^ 64 - 1) := by
    have hst := hT.state
    rw [h.act.none.2] at hst
    cases hb : (bufOf P i).state with
    | none => rw [hb] at hst; exact ⟨rfl, hst⟩
    | some _ => rw [hb] at hst; exact hst.elim
  let n := newVecs c r i d
  have hn0 : 0 < n := Nat.mul_pos (by omega) (by unfold Summand.width; omega)
  have hvm : (v, 192 * n) ∈ P.blocks c.a.n ++ ([] ++ [(v, 192 * n)]) ++ pv.block 1 := List.mem_append_left _ (List.mem_append_right _ (.head _))
  have hv := own_live hk hvm
  have hv2 : 192 * n < 2 ^ 56 := hv.2.2.2.1
  let u := (F192.ofE (got c r i d).2.2.2)
  let A := off (recOf P i) 152
  have eA : A.toNat = (recOf P i).toNat + 152 := toNat_add_ofNat _ _ (by omega)
  have bk : A + BitVec.ofInt 64 (-152) = recOf P i := by
    show recOf P i + BitVec.ofNat 64 152 + BitVec.ofInt 64 (-152) = _
    rw [BitVec.add_assoc, show BitVec.ofNat 64 152 + BitVec.ofInt 64 (-152) = 0#64 by decide, BitVec.add_zero]
  have inA : ∀ q, InRange A 24 q → InRange (recOf P i) tableBytes q := fun q hq ↦ by
    rw [inRange_iff (by rw [eA]; omega), eA] at hq
    exact (inRange_iff (by simp only [tableBytes]; omega)).mpr (by simp only [tableBytes]; omega)
  let vs : List (BitVec 64) := [A, BitVec.ofNat 64 n, v, 0, 0, 0, 0, 0, 0, u.c0, u.c1] ++ List.replicate 19 0 ++ uppers m .mm13
  have hrs : recordT.regions (gh c vs) = frameReg c.m0 :: [(A, 24)] := rfl
  have hreg : (recordT.regions (gh c vs))[1]? = some (A, 24) := by rw [hrs]; rfl
  refine held_walk [(1, 24)] (V := fun q ↦ InRange A 24 q) (st := ⟨m, _⟩) (fun q hq ↦ ⟨_, tables_mem, s2 q (inA q hq)⟩) H hk h0.body.rbp hp wRecord hrs ⟨s1.part (o := 152) (k := 24) (by simp only [tableBytes]; omega) (by decide), trivial⟩ ⟨trivial, trivial⟩
    (fun w hw ↦ ?_) rfl rfl trivial ⟨frame_in H hrs (.of h.record (congrArg BitVec.toNat bk)), ?_, frame_in H hrs (.ofNat h.vec.1), frame_in H hrs (.of h.vec.2 rfl), trivial⟩ trivial trivial
    (fun p hp ↦ mem_of_allOf (l := [(RegMm.mm13, eight (.var 28) (.var 29) 49)]) (P := fun p : RegMm × List Sym ↦ VecOk (recordT.envAt k (gh c vs) m) p.2 (m.zmms.get512 p.1)) ⟨vec_two h.msg.quadratic.1 rfl, trivial⟩ hp)
    (frame_bounds H hrs (bs := [(96, 16)]) (by decide)) ⟨trivial, trivial⟩ (Reaches.refl _) ⟨⟨8, [], [(1, 0, 24)], depth c.m0, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1' same ↦ ?_⟩, trivial⟩
  · rw [List.mem_singleton.mp hw]
    refine ⟨by decide, fun b n hb ↦ ?_⟩
    rw [hreg] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    exact ⟨le_rfl, fun _ h ↦ h⟩
  · show ByteWord m.dmem (A + BitVec.ofNat 64 0) 8 _
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact .of (wordAt_of_usizeAt hst0.2) rfl
  have rg := fun {q v} (hx : SState.reg _ q = some v) ↦ tmpl_reg hl1 hx
  have rw8 := fun {o : Nat} {x : Sym} (hx : hasWord recordT wRecord.S0 1 o x = true) ↦ leaf_word hl1.1 hx hreg
  have hs : ∀ q, ¬ scratchRet c.m0 c.S q → ¬ InRange (recOf P i) tableBytes q → st1.data.dmem.get? q = m.dmem.get? q := fun q h1 h2 ↦ same q h1 fun hx ↦ h2 (inA q hx)
  have s0 := s1' [(v, 192 * n)] fun b hb ↦ by
    rw [List.mem_singleton.mp hb]
    refine ⟨hvm, fun q hq hx ↦ ?_⟩
    have e := own_eq hk hvm tables_mem hq (s2 q (inA q hx))
    exact (List.nodup_append.mp (List.nodup_append.mp (own_nodup hk)).1).2.2 _ (List.mem_append_left _ (.head _)) _ (.head _) e.symm
  have hrec : ∀ o k, o + k ≤ 152 ∨ 176 ≤ o ∧ o + k ≤ 224 → Same m.dmem st1.data.dmem (off (recOf P i) o) k := fun o k ho j hj ↦ by
    have e : (off (recOf P i) o + BitVec.ofNat 64 j).toNat = (recOf P i).toNat + (o + j) := by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact toNat_add_ofNat _ _ (by omega)
    refine same _ (s1.stack _ ((inRange_iff (by simp only [tableBytes]; omega)).mpr (by rw [e]; simp only [tableBytes]; omega))) fun hx ↦ ?_
    rw [inRange_iff (by rw [eA]; omega), eA, e] at hx
    omega
  have hb := h0.keep_bufs H hs
  have hsl : ∀ x, x ∈ (joined c r i v P d).blocks → x ∈ (bufOf P i).blocks ∨ x = (v, 192 * n) := fun x hx ↦ by
    rw [blocks_state hst0.1 hn0] at hx
    exact (List.mem_append.mp hx).imp_right List.mem_singleton.mp
  have ew : ∀ o, A + BitVec.ofNat 64 o = off (recOf P i) (152 + o) := fun o ↦ by show recOf P i + _ + _ = recOf P i + _; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have e0 : A + BitVec.ofNat 64 0 = A := BitVec.add_zero _
  have us := fun {o : Nat} {x : Sym} {y : Nat} (hx : hasWord recordT wRecord.S0 1 o x = true) (e : (x.eval (recordT.envAt k (gh c vs) m)).toNat = y) ↦ (by
    have h : ProverAsm.Runtime.WordAt st1.data.dmem (A + BitVec.ofNat 64 o) 8 (x.eval (recordT.envAt k (gh c vs) m)).toNat := rw8 hx
    rw [e] at h
    exact usizeAt_of_wordAt h (e ▸ BitVec.isLt _) : UsizeAt st1.data.dmem (A + BitVec.ofNat 64 o) y)
  have en : (BitVec.ofNat 64 n).toNat = n := ofNat_word (by omega)
  have cap : UsizeAt st1.data.dmem A n := e0 ▸ us (o := 0) (x := .var 20) (by decide +kernel) en
  have hT' : TableAt st1.data.dmem (recOf P i) (joined c r i v P d) (c.a.bufs.getD i default).slice (rowsAt c.a r) { tab d i with state := some (got c r i d).1 } := by
    refine ⟨?_, ?_, ⟨⟨⟨n, cap, us (o := 8) (x := .var 21) (by decide +kernel) rfl, us (o := 16) (x := .var 20) (by decide +kernel) en, le_rfl, by omega, hv.2.2.1, by have := h.align; simp only; omega⟩, cap⟩, h.align, hv.2.1, fun j hj ↦ x8_keep (h.state j hj) ((s0.blocks.same (.head _) le_rfl).part _ _ (by have hj : j < n := hj; simp only; omega))⟩, ⟨usize_keep hT.cols.1 (hrec 176 8 (by omega)), usize_keep hT.cols.2 (hrec 184 8 (by omega))⟩,
      usize_keep hT.tau (hrec 192 8 (by omega)), ea_keep hT.weight (hrec 200 24 (by omega))⟩
    · exact hT.next.keep (by have := hrec 0 56 (by omega); rwa [off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this)
    · have := hT.form.keep (hrec 56 96 (by omega)) hb
      exact ⟨this.lin, this.groups, this.rights, this.used, this.constant⟩
  have ht := h0.touch (b := joined c r i v P d) (xb' := []) (σ'' := σ') (lines' := lines) he H s0.rbp s0.frame hs (k1.perm (put_perm (hbl.symm ▸ hi) (blocks_state hst0.1 hn0) _)) hT' (by decide) (by decide)
  have w := fun {os : List Nat} {o v : Nat} (hc : clearAll [] os = true) (ho : o ∈ os) (hw : FW c m o v) ↦ s0.word hc ho hw
  refine .done _ (.inl ⟨hl1.2.2, by rw [taken_new h.act.none.1]; exact ht, h.act.tau, h.act.none.1, h.act.saved.stay s0, ⟨w (os := [2480]) (by decide) (by decide) h.act.coord.1, w (os := [2488]) (by decide) (by decide) h.act.coord.2.1,
    w (os := [1120]) (by decide) (by decide) h.act.coord.2.2.1, w (os := [1312]) (by decide) (by decide) h.act.coord.2.2.2⟩, (rg (q := .rbx) (v := .ptr 1 (-152)) (by decide +kernel)).trans bk, (rg (q := .r14) (v := .reg .r14) (by decide +kernel)).trans h.act.r14,
    (rg (q := .r12) (v := .reg .r12) (by decide +kernel)).trans h.act.r12, h.msg.stay s0 (lanes_at hl1.1 (q := .mm13) (a := .var 28) (b := .var 29) (by decide +kernel)) (rg (q := .r15) (v := .reg .r15) (by decide +kernel))⟩)

/-! ## The waiting sum -/

/-- **`Turn` across a step that writes the waiting sum alone.** -/
theorem Turn.waiting {ts : List Table} {w w' x : E} (he : Entry c) (H : HomeC c) (h : Turn c r i xb ts w x σ' lines P d sp bytes pv m) (s : Stay c L bs m m') (hk : KeptC c (depth c.m0) σ'' lines' (P.blocks c.a.n ++ xb' ++ pv.block 1) m')
    (hb : ∀ b ∈ P.blocks c.a.n ++ pv.block 1, b ∈ bs) (hw : SplitAt m'.dmem (tf c.m0 1872) (tf c.m0 1272) w')
    (hc : (clearAll L [632, 440, 1936] && clearAll L [1344, 1352, 1360, 1280, 1288, 312, 1264, 1904] && clearAll L [88, 1912, 1920] && clearAll L [1712, 672] && clearAll L [1296] && clearAll L [152, 536, 680, 1944, 1928] &&
      clearAll L [576, 256] && clearAll L [1888, 1896] && clearAll L [192, 200] && clearAll L [1664, 1672]) = true := by decide) : Turn c r i xb' ts w' x σ'' lines' P d sp bytes pv m' := by
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩ := hc
  have hch := (he.sizes h.words.lt.le h.run).2
  have W1 := h.words1.stay s c2
  have hb1 : ∀ b ∈ P.blocks c.a.n, b ∈ bs := fun b hx ↦ hb b (List.mem_append_left _ hx)
  exact ⟨h.lt, h.run, h.body.stay he H s hk fun b hx ↦ hb b (List.mem_append_right _ hx), h.words0.stay s c1, ⟨W1.tables, W1.eqr, W1.chi, W1.limit, W1.align⟩, h.words2.stay s c3 c4,
    tables_stay h.tables h.six.le s fun b hx ↦ hb1 b (List.mem_append_left _ hx), h.six, eqr_stay h.eqr s hb1 c5, chi_stay h.chi hch.le s hb1, h.words.stay s c6, s.word c7 (by decide) h.triple,
    ⟨low_stay h.sums.k s c8, low_stay h.sums.claim s c9, hw⟩, s.word c7 (by decide) h.claimHi, low_stay h.quadratic s c10⟩

/-- **The table's part goes to the waiting sum**, and the endpoint that the round sends is chosen. -/
theorem mix (he : Entry c) (hp : Placed tableCode k) (hS : 3952 ≤ c.S) : Stretch k 2038 (Stored c r i σ' lines P d sp bytes pv) (At k 1354 (Taken c r i σ' lines P d sp bytes pv)) := by
  intro m h
  have H : HomeC c := he.home hS
  have h0 := h.turn
  have hk := h0.keptC H
  obtain ⟨n1, ⟨n2, n3⟩, n4⟩ := Eval.nib_word he H hk
  have g8 : ∀ o, tf c.m0 o + 8#64 = tf c.m0 (o + 8) := fun o ↦ (gf_add c.m0 o 8).symm
  let z := c.a.zeta.getD (varAt c.a r) 0
  let a := (got c r i d).2.1
  let b := (got c r i d).2.2.1
  let x := (got c r i d).2.2.2
  let w := (msgsAt c.a r i d).2.2
  have w360 : ProverAsm.Runtime.WordAt m.dmem (gf c.m0 360) 8 _ := (g8 352) ▸ h.msg.zero.1.2
  have w328 : ProverAsm.Runtime.WordAt m.dmem (gf c.m0 328) 8 _ := (g8 320) ▸ h.msg.one.1.2
  have w1880 : ProverAsm.Runtime.WordAt m.dmem (gf c.m0 1880) 8 _ := (g8 1872) ▸ h0.sums.waiting.1.2
  let vs : List (BitVec 64) := [addrOf ".LCPI336_5", (F192.ofE z).c0, (F192.ofE z).c1, (F192.ofE z).c2, (F192.ofE a).c0, (F192.ofE a).c1, (F192.ofE a).c2, (F192.ofE b).c0, (F192.ofE b).c1, (F192.ofE x).c0, (F192.ofE x).c1, (F192.ofE b).c2, (F192.ofE w).c0,
    (F192.ofE w).c1, (F192.ofE w).c2] ++ List.replicate 15 0 ++ uppers m .mm13
  have hrs : mixT.regions (gh c vs) = frameReg c.m0 :: [(addrOf ".LCPI336_5", 16)] := rfl
  refine table_walk_of (st := ⟨m, _⟩) H hk h0.body.rbp hp wMix hrs ⟨n1, trivial⟩ ⟨trivial, trivial⟩ rfl rfl trivial
    ⟨frame_in H hrs (.of h.coord.1 rfl), frame_in H hrs (.of h.coord.2.1 rfl), frame_in H hrs (.of h.coord.2.2.1 rfl), frame_in H hrs (.of h.coord.2.2.2 rfl), frame_in H hrs (.of h.msg.zero.1.1 rfl), frame_in H hrs (.of w360 rfl),
      frame_in H hrs (.of h.msg.zero.2 rfl), frame_in H hrs (.of h.msg.one.2 rfl), frame_in H hrs (.of h.msg.one.1.1 rfl), frame_in H hrs (.of w328 rfl), frame_in H hrs (.of h0.sums.waiting.1.1 rfl), frame_in H hrs (.of w1880 rfl),
      frame_in H hrs (.of h0.sums.waiting.2 rfl), n2, n3, trivial⟩ ⟨rfl, trivial⟩ trivial
    (fun p hp ↦ mem_of_allOf (l := [(RegMm.mm13, eight (.var 28) (.var 29) 49)]) (P := fun p : RegMm × List Sym ↦ VecOk (mixT.envAt k (gh c vs) m) p.2 (m.zmms.get512 p.1)) ⟨vec_two h.msg.quadratic.1 rfl, trivial⟩ hp) (fun p hp ↦ ?_) ⟨trivial, trivial⟩ (Reaches.refl _)
    ⟨⟨8, [(1272, 1280), (1872, 1888)], depth c.m0, by decide +kernel, by omega, fun st1 hl1 _ k1 s ↦ ?_⟩, trivial⟩
  · rcases List.mem_append.mp hp with hp | hp
    · exact frame_bounds H hrs (bs := [(32, 16), (320, 16), (352, 16), (1872, 16), (2480, 16)]) (by decide) p hp
    rw [List.mem_singleton.mp hp]
    show ((addrOf ".LCPI336_5" + BitVec.ofInt 64 0) &&& 15#64).toNat < 1
    rw [add_ofInt_zero, BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  obtain ⟨t1, t2, t3, t4, t5⟩ := mix_sums
  let env := mixT.envAt k (gh c vs) m
  have tw := fun {o v} (hx : hasWord mixT wMix.S0 0 (o + 8) v = true) ↦ tmpl_word H hrs hl1 (o := o) (v := v) hx
  have rg := fun {q v} (hx : SState.reg _ q = some v) ↦ tmpl_reg hl1 hx
  have hz0 : (Sym.var 20).eval env = (F192.ofE z).c0 := rfl
  have hz1 : (Sym.var 21).eval env = (F192.ofE z).c1 := rfl
  have hz2 : (Sym.var 22).eval env = (F192.ofE z).c2 := rfl
  obtain ⟨e0, e1, e2⟩ := eval_mix env (a := .var 20) (b := .var 21) (c := .var 22) (x := .var 23) (y := .var 24) (z := .var 25) (u := .var 26) (v := .var 27) (w := .var 30) (s0 := .var 31) (s1 := .var 32) (s2 := .var 33)
    (g := z) (p := a) (q := b) (t := w) hz0 hz1 hz2 rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have et := taken_new (c := c) (r := r) h.none
  have ew : w + ((1 + z) * a + z * b) = (msgsAt c.a r i d).2.2 + (taken c.a r i d).2.2 := by rw [et]
  have hw : SplitAt st1.data.dmem (tf c.m0 1872) (tf c.m0 1272) ((msgsAt c.a r i d).2.2 + (taken c.a r i d).2.2) := by
    have a0 := tw (o := 1872) t1
    have a1 := tw (o := 1880) t2
    have a2 := tw (o := 1272) t3
    rw [← ew]
    exact ⟨⟨e0 ▸ a0, by rw [g8]; exact e1 ▸ a1⟩, e2 ▸ a2⟩
  have v0 := lanes_at hl1.1 t4
  rw [eval_pickS env hz0 hz1 hz2, eval_pickS env hz0 hz1 hz2] at v0
  have rx := rg (of_decide_eq_true t5)
  have hrx : reg st1.data .rax = if z = 0 then (F192.ofE b).c2 else (F192.ofE a).c2 := by
    rw [rx]
    show (if (!(zeroS (.var 20) (.var 21) (.var 22)).eval env) = true then (F192.ofE a).c2 else (F192.ofE b).c2) = _
    rw [eval_zeroS env hz0 hz1 hz2]
    by_cases hz : z = 0 <;> simp [hz]
  refine .done _ (.inl ⟨hl1.2.2, h0.waiting he H s k1 (fun b hb ↦ (List.mem_append.mp hb).elim (fun hb ↦ List.mem_append_left _ (List.mem_append_left _ hb)) (List.mem_append_right _)) hw, by rw [h.tau]; omega, h.saved.stay s,
    (rg (q := .rbx) (v := .reg .rbx) (by decide +kernel)).trans h.rbx, (rg (q := .r14) (v := .reg .r14) (by decide +kernel)).trans h.r14, (rg (q := .r12) (v := .reg .r12) (by decide +kernel)).trans h.r12, ?_, ?_⟩)
  · rw [et]
    show Mm _ _ (F192.ofE (if z = 0 then b else a)).c0 (F192.ofE (if z = 0 then b else a)).c1 ∧ _ = (F192.ofE (if z = 0 then b else a)).c2
    by_cases hz : z = 0
    · rw [ite_eq_left hz] at v0 hrx ⊢; rw [ite_eq_left hz] at v0; exact ⟨v0, hrx⟩
    · rw [ite_eq_right hz] at v0 hrx ⊢; rw [ite_eq_right hz] at v0; exact ⟨v0, hrx⟩
  · rw [et]
    exact ⟨lanes_at hl1.1 (q := .mm13) (a := .var 28) (b := .var 29) (by decide +kernel), (rg (q := .r15) (v := .reg .r15) (by decide +kernel)).trans h.msg.quadratic.2⟩

end

end

#guard_axioms lin_free
#guard_axioms record
#guard_axioms mix

end ProverAsm.Bus.X64.Table.Prove.Msg
