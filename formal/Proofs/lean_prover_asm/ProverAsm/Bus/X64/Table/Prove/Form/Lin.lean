module

public import ProverAsm.Bus.X64.Table.Prove.Form.Input
public import ProverAsm.Bus.X64.Table.Prove.Form.Math
public import ProverX64V3Clmul.Execute.ExecOnce.LoopKit
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.BodyKit.Ev
import ProverAsm.Bus.X64.Table.Prove.Form.LinWalks
import all ProverAsm.Bus.X64.Table.Prove.Form.LinWalks
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# The linear part of a form (84 to 185)

`lin_part`: from the head of the loop over the tables to `LinDone`: the nonzero coefficients with their columns are in the `Vec` `v`, or an allocation was refused.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Form

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Mle (F192.ofE)
open ProverAsm.Statement.RawVec (coreReserveSym eventGrowOneSym)
open ProverX64V3Clmul.Runtime (AllocAbort GrowOneAbortFor GrowFits)
open LeanVM.Parameters

set_option Elab.async false
set_option linter.unusedSectionVars false

@[expose] public section

/-- **The functions that `Form::new` calls**, `Sm` bytes of stack for those of the C library and `Sr` for the others. -/
structure Callees [Host] (X : Ctx) (Sm Sr : Nat) : Prop where
  malloc : MallocSpec X.c.rt Sm
  calloc : CallocSpec X.c.rt Sm
  free : FreeSpec X.c.rt Sm
  libc : Sm + 3840 + 112 ≤ X.c.S
  lin : ReserveFits coreReserveSym 32 8 X.c.rt Sr
  used : ReserveFits coreReserveSym 8 8 X.c.rt Sr
  block : GrowOneAbortFor ProverX64V3Clmul.Execute.ExecOnce.blockGrowOneSym 40 8 X.c.rt Sr
  event : GrowOneAbortFor eventGrowOneSym 32 8 X.c.rt Sr
  usize : GrowOneAbortFor ProverX64V3Clmul.Execute.ExecOnce.usizeGrowOneSym 8 8 X.c.rt Sr
  rest : Sr + 3840 + 112 ≤ X.c.S

/-- All held blocks. -/
abbrev Ctx.own (X : Ctx) (bl : List (BitVec 64 × Nat)) : List (BitVec 64 × Nat) := bl ++ X.P.tabs ++ X.pv.block 1

/-- **Before coefficient `t`** (106), all before it zero. -/
structure LinStart [Host] (X : Ctx) (t : Nat) (σ' : RtState) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (X.k + 106)
  bld : Bld X σ' [] st
  lt : t < X.n
  zero : linOf (X.t.coeffs.take t) = []
  rdx : reg st.data .rdx = BitVec.ofNat 64 t
  rcx : reg st.data .rcx = off X.b.coeffs (24 * t)
  rax : reg st.data .rax = BitVec.ofNat 64 (24 * (X.n - t))
  stop : FW X.c st.data 192 (off X.b.coeffs (24 * X.n)).toNat

/-- **Before coefficient `t`** (138), a term pushed before. -/
structure LinLoop [Host] (X : Ctx) (t : Nat) (σ' : RtState) (v : VecHdr) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (X.k + 138)
  bld : Bld X σ' (v.block 32) st
  lt : t < X.n
  hdr : HdrAt X st.data 704 v
  buf : Buf st.data.dmem v 4 linR (linOf (X.t.coeffs.take t))
  pos : 0 < v.cap.toNat
  rdx : reg st.data .rdx = BitVec.ofNat 64 t
  r15 : reg st.data .r15 = off X.b.coeffs (24 * t)
  rax : reg st.data .rax = v.ptr
  r14 : reg st.data .r14 = BitVec.ofNat 64 (linOf (X.t.coeffs.take t)).length
  stop : FW X.c st.data 192 (off X.b.coeffs (24 * X.n)).toNat

/-- **The linear part is built** (185): its buffer is `v`, its capacity at 1408, its address at 544. -/
structure LinDone [Host] (X : Ctx) (σ' : RtState) (v : VecHdr) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (X.k + 185)
  bld : Bld X σ' (v.block 32) st
  cap : FW X.c st.data 1408 v.cap.toNat
  ptr : FW X.c st.data 544 v.ptr.toNat
  buf : Buf st.data.dmem v 4 linR (linOf X.t.coeffs)
  r14 : reg st.data .r14 = BitVec.ofNat 64 (linOf X.t.coeffs).length

end

section
variable [Host] {X : Ctx} {σ' σ'' : RtState} {st st' : MachineState} {v v' : VecHdr} {t Sm Sr : Nat}

omit [Host] in
public theorem limb_zero {x : E} : (limb x 1 ||| limb x 0) ||| limb x 2 = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h := BitVec.or_eq_zero_iff.mp h
    have h1 := BitVec.or_eq_zero_iff.mp h.1
    have e : ∀ y : E, (F192.ofE y).toE = y := fun y ↦ rfl
    have : F192.ofE x = F192.ofE 0 := by
      have e1 : F192.ofE x = ⟨limb x 0, limb x 1, limb x 2⟩ := rfl
      rw [e1, h1.1, h1.2, h.2]; rfl
    rw [← e x, this, e]
  · rintro rfl; rfl

omit [Host] in
public theorem linOf_length (l : List E) : (linOf l).length ≤ l.length := by
  unfold linOf
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by rw [List.length_zipIdx])

omit [Host] in
public theorem linOf_lt {l : List E} : ∀ x ∈ linOf l, x.1 < l.length := fun x hx ↦ by
  unfold linOf at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  have := (List.mem_zipIdx (x := y.1) (i := y.2) (List.mem_filter.mp hy).1).2.1
  simpa using this

omit [Host] in
public theorem form_sites : ∀ i ∈ [(121, "malloc@GOTPCREL"), (286, "malloc@GOTPCREL"), (382, "calloc@GOTPCREL")], ((callsIn tableCode 0 tableCode.length).contains (i.1, some i.2)) = true :=
  List.all_eq_true.mp (by set_option maxRecDepth 100000 in decide +kernel :
    ([(121, "malloc@GOTPCREL"), (286, "malloc@GOTPCREL"), (382, "calloc@GOTPCREL")].all fun i ↦ (callsIn tableCode 0 tableCode.length).contains (i.1, some i.2)) = true)

omit [Host] in
public theorem reserve_sub : (((callsIn tableCode 0 tableCode.length).filterMap (·.2)).filter fun l ↦ l ∉ stopEntries ∧ '@' ∉ l.toList).contains coreReserveSym = true := by
  set_option maxRecDepth 100000 in decide +kernel

/-- What the linear part comes to. -/
def LinNext (X : Ctx) (t : Nat) (st : MachineState) : Prop := (∃ σ' v, LinLoop X t σ' v st) ∨ ∃ σ' v, LinDone X σ' v st

/-- **The next coefficient, or the end.** -/
theorem lin_next (ht : t < X.n) (B : Bld X σ' (v.block 32) st) (hdr : HdrAt X st.data 704 v) (hb : Buf st.data.dmem v 4 linR (linOf (X.t.coeffs.take (t + 1)))) (hp : 0 < v.cap.toNat)
    (hrdx : reg st.data .rdx = BitVec.ofNat 64 (t + 1)) (h15 : reg st.data .r15 = off X.b.coeffs (24 * (t + 1))) (hax : reg st.data .rax = v.ptr) (h14 : reg st.data .r14 = BitVec.ofNat 64 (linOf (X.t.coeffs.take (t + 1))).length)
    (hs : FW X.c st.data 192 (off X.b.coeffs (24 * X.n)).toNat)
    (hpc : (st.pc = Host.addrOf (X.k + 138) ∧ off X.b.coeffs (24 * (t + 1)) ≠ off X.b.coeffs (24 * X.n)) ∨
      (st.pc = Host.addrOf (X.k + 185) ∧ off X.b.coeffs (24 * (t + 1)) = off X.b.coeffs (24 * X.n) ∧ X.n < 2 ^ 52 ∧ FW X.c st.data 1408 v.cap.toNat ∧ FW X.c st.data 544 v.ptr.toNat)) : LinNext X (t + 1) st := by
  rcases hpc with ⟨hpc, hne⟩ | ⟨hpc, he, hn, h1, h2⟩
  · exact .inl ⟨σ', v, hpc, B, Nat.lt_of_le_of_ne ht fun e ↦ hne (by rw [e]), hdr, hb, hp, hrdx, h15, hax, h14, hs⟩
  · have e : t + 1 = X.n := by
      have := (off_eq (by omega) (by omega)).mp he
      omega
    have e2 : X.t.coeffs.take (t + 1) = X.t.coeffs := List.take_of_length_le (by rw [e])
    rw [e2] at hb h14
    exact .inr ⟨σ', v, hpc, B, h1, h2, hb, h14⟩

/-- **A term is written** (161): `t` is its column, the buffer has a place. -/
structure LinPut [Host] (X : Ctx) (t : Nat) (σ' : RtState) (v : VecHdr) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (X.k + 161)
  bld : Bld X σ' (v.block 32) st
  lt : t < X.n
  nz : X.t.coeffs[t] ≠ 0
  hdr : HdrAt X st.data 704 v
  buf : Buf st.data.dmem v 4 linR (linOf (X.t.coeffs.take t))
  room : (linOf (X.t.coeffs.take t)).length < v.cap.toNat
  r15 : reg st.data .r15 = BitVec.ofNat 64 t
  limbs : reg st.data .rbx = limb X.t.coeffs[t] 0 ∧ reg st.data .r12 = limb X.t.coeffs[t] 1 ∧ reg st.data .r13 = limb X.t.coeffs[t] 2
  rax : reg st.data .rax = v.ptr
  r14 : reg st.data .r14 = BitVec.ofNat 64 (linOf (X.t.coeffs.take t)).length
  stop : FW X.c st.data 192 (off X.b.coeffs (24 * X.n)).toNat
  next : FW X.c st.data 384 (off X.b.coeffs (24 * (t + 1))).toNat ∧ FW X.c st.data 480 (BitVec.ofNat 64 (t + 1)).toNat

theorem lin_put (G : Good X) (C : LinPut X t σ' v st) : Goes X (LinNext X (t + 1)) st := by
  obtain ⟨hpc, B, ht, hnz, hdr, hb, hroom, h15, ⟨hbx, h12, h13⟩, hax, h14, hs, h384, h480⟩ := C
  have hk := B.kept G
  obtain ⟨-, -, hn, -⟩ := G.sizes
  have hts := linOf_take_succ X.t.coeffs ht
  rw [ite_eq_left hnz] at hts
  have hbm : (v.ptr, 32 * v.cap.toNat) ∈ v.block 32 := by rw [block_pos (by omega)]; exact List.mem_singleton_self _
  have hbo : (v.ptr, 32 * v.cap.toNat) ∈ v.block 32 ++ X.P.tabs ++ X.pv.block 1 := List.mem_append_left _ (List.mem_append_left _ hbm)
  have hsz := hb.size
  generalize hl : linOf (X.t.coeffs.take t) = l at *
  have key : ∀ (lf : Leaf) (st1 : MachineState), (regsAt lf.S [(.rdx, .var 29), (.r15, .var 28), (.rax, .var 26), (.r14, .bin .add .W64 (.var 27) (.lit 1))] && wordsAt linPutT lf.S 1 [(0, .var 20), (8, .var 21), (16, .var 22), (24, .var 23)]) = true →
      lf.Holds (linPutT.envAt X.k (gh X.c [off v.ptr (32 * l.length), BitVec.ofNat 64 t, limb X.t.coeffs[t] 0, limb X.t.coeffs[t] 1, limb X.t.coeffs[t] 2, off X.b.coeffs (24 * X.n), v.cap, v.ptr, BitVec.ofNat 64 l.length,
        off X.b.coeffs (24 * (t + 1)), BitVec.ofNat 64 (t + 1)]) st.data) X.k st1 → Reaches X.s0 st1 → KeptC X.c (depth X.c.m0) σ' X.lines (v.block 32 ++ X.P.tabs ++ X.pv.block 1) st1.data →
      (∀ L, clearAll L [704, 712, 192] = true → clearAll L baseOs = true → Stay X.c L X.rest st.data st1.data →
      (∀ i < 32 * v.cap.toNat, (i < 32 * l.length + 0 ∨ 32 * l.length + 32 ≤ i) → st1.data.dmem.get? (off v.ptr i) = st.data.dmem.get? (off v.ptr i)) →
      ((st1.pc = Host.addrOf (X.k + 138) ∧ off X.b.coeffs (24 * (t + 1)) ≠ off X.b.coeffs (24 * X.n)) ∨
      (st1.pc = Host.addrOf (X.k + 185) ∧ off X.b.coeffs (24 * (t + 1)) = off X.b.coeffs (24 * X.n) ∧ X.n < 2 ^ 52 ∧ FW X.c st1.data 1408 v.cap.toNat ∧ FW X.c st1.data 544 v.ptr.toNat)) → LinNext X (t + 1) st1) := fun lf st1 ok hl hr1 k1 L hL hL2 s1 q1 hp ↦ by
    simp only [Bool.and_eq_true] at ok
    obtain ⟨r1, r2, r3, r4, -⟩ := leaf_regs hl ok.1
    obtain ⟨w0, w1, w2, w3, -⟩ := leaf_words hl ok.2 (b := off v.ptr (32 * l.length)) (n := 32) rfl
    ev at r1 r2 r3 r4 w0 w1 w2 w3
    refine lin_next (v := v) ht (B.step G s1 k1 (fun _ hx ↦ hx) hr1 hL2) ⟨s1.word hL (by decide) hdr.1, s1.word hL (by decide) hdr.2⟩ ?_ (by omega) r1 r2 r3 (r4.trans ?_) (s1.word hL (by decide) hs) hp
    · rw [hts]
      refine hb.push hroom (fun i hi hx ↦ q1 i hi (by omega)) fun j hj ↦ ?_
      interval_cases j
      exacts [at_place w0 (by omega), at_place w1 (by omega), at_place w2 (by omega), at_place w3 (by omega)]
    · rw [hts, List.length_append]; word
  refine form_walk (A := linPutT) (vs := [off v.ptr (32 * l.length), BitVec.ofNat 64 t, limb X.t.coeffs[t] 0, limb X.t.coeffs[t] 1, limb X.t.coeffs[t] 2, off X.b.coeffs (24 * X.n), v.cap, v.ptr, BitVec.ofNat 64 l.length,
        off X.b.coeffs (24 * (t + 1)), BitVec.ofNat 64 (t + 1)]) (rs := [(off v.ptr (32 * l.length), 32)]) (bs := []) G hk B.body.rbp wLinPut rfl ⟨win_seen G hk hbo (by simp only; omega) (by decide), trivial⟩ ⟨trivial, trivial⟩ hpc rfl
    ⟨h15, hbx, h12, h13, hax, h14, trivial⟩ ⟨frame_in G.H rfl (.of hs rfl), frame_in G.H rfl (.of hdr.1 rfl), frame_in G.H rfl (.of hdr.2 rfl), frame_in G.H rfl (.of h384 rfl), frame_in G.H rfl (.of h480 rfl), trivial⟩ trivial ⟨?_, trivial⟩ (fun _ h ↦ by cases h) rfl rfl
    ⟨trivial, trivial, trivial⟩ B.reach
    ⟨⟨8, [(720, 728), (1408, 1416), (544, 552)], depth X.c.m0, by omega, .inr ⟨1, 0, 32, (v.ptr, 32 * v.cap.toNat), 32 * l.length, 32, by decide +kernel, hbo, rfl, by simp only; omega, le_rfl, fun st1 hl hr1 k1 s1 q1 ↦ ?_⟩⟩,
      ⟨8, [(720, 728)], depth X.c.m0, by omega, .inr ⟨1, 0, 32, (v.ptr, 32 * v.cap.toNat), 32 * l.length, 32, by decide +kernel, hbo, rfl, by simp only; omega, le_rfl, fun st1 hl hr1 k1 s1 q1 ↦ ?_⟩⟩, trivial⟩
  · ev; word
  · obtain ⟨c1, -⟩ := hl.2.1
    obtain ⟨w1, w2, -⟩ := leaf_fws G.H rfl hl (l := [(1408, .var 25), (544, .var 26)]) (by decide +kernel)
    ev at c1 w1 w2
    exact .done _ (.inl (key _ _ (by decide +kernel) hl hr1 k1 _ (by decide +kernel) (by decide +kernel) (s1 _ rest_sub (not_rest hk hbm)) q1 (.inr ⟨hl.2.2, c1, hn, w1, w2⟩)))
  · obtain ⟨c1, -⟩ := hl.2.1
    ev at c1
    exact .done _ (.inl (key _ _ (by decide +kernel) hl hr1 k1 _ (by decide +kernel) (by decide +kernel) (s1 _ rest_sub (not_rest hk hbm)) q1 (.inl ⟨hl.2.2, c1⟩)))

/-- **A coefficient, all before it zero.** -/
theorem zero_turn (G : Good X) (F : Callees X Sm Sr) (C : LinStart X t σ' st) : Goes X (fun st' ↦ (∃ σ'', LinStart X (t + 1) σ'' st') ∨ LinNext X (t + 1) st') st := by
  obtain ⟨hpc, B, ht, hz, hdx, hcx, hax, hs⟩ := C
  have hk := B.kept G
  obtain ⟨-, -, hn, -⟩ := G.sizes
  obtain ⟨sc, wc⟩ := G.coef hk ht
  have hsy : "malloc" ∈ runtimeSyms := by decide +kernel
  have hts := linOf_take_succ X.t.coeffs ht
  rw [hz, List.nil_append] at hts
  refine form_walk (A := zeroT) (vs := [off X.b.coeffs (24 * t), gotAddr "malloc", BitVec.ofNat 64 t, BitVec.ofNat 64 (24 * (X.n - t)), limb X.t.coeffs[t] 0, limb X.t.coeffs[t] 1, limb X.t.coeffs[t] 2])
    (rs := [(off X.b.coeffs (24 * t), 24), (gotAddr "malloc", 8)]) (bs := []) G hk B.body.rbp wZero rfl ⟨sc, got_seen G.H hk hsy, trivial⟩ ⟨⟨.inl rfl, trivial⟩, trivial, trivial⟩ hpc rfl
    ⟨hdx, hcx.trans (add_ofInt_zero _).symm, hax, trivial⟩ ⟨.of (wc 0 (by decide)) rfl, .of (wc 1 (by decide)) rfl, .of (wc 2 (by decide)) rfl, ?_, trivial⟩ ⟨rfl, trivial⟩ trivial (fun _ h ↦ by cases h) rfl rfl
    ⟨trivial, trivial, rfl, trivial⟩ B.reach
    ⟨⟨8, [(1408, 1416), (544, 552)], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, ⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩,
      ⟨0, [(480, 488)], depth X.c.m0 + 8, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, trivial⟩
  · show ByteWord st.data.dmem (gotAddr "malloc" + BitVec.ofNat 64 0) 8 (Kraken.Labels.label! "malloc").toBitVec
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact got_label hk hsy
  -- The last one, zero.
  · obtain ⟨c1, c2, -⟩ := hl.2.1
    ev at c1 c2
    have hx := limb_zero.mp c2
    rw [ite_eq_right (not_not.mpr hx)] at hts
    rw [num_dec (k := 24) rfl (by omega), num_eq (by omega) (by omega)] at c1
    have e : t + 1 = X.n := by omega
    have e2 : X.t.coeffs.take (t + 1) = X.t.coeffs := List.take_of_length_le (by rw [e])
    rw [e2] at hts
    obtain ⟨w1, w2, -⟩ := leaf_fws G.H rfl hl (l := [(1408, .lit 0), (544, .lit 8)]) (by decide +kernel)
    obtain ⟨r1, -⟩ := leaf_regs hl (l := [(.r14, .lit 0)]) (by decide +kernel)
    refine .done _ (.inl (.inr (.inr ⟨σ', ⟨0, 8⟩, hl.2.2, B.step (bl' := []) G s1 k1 (fun b hb ↦ hb) hr1, w1, w2, ?_, ?_⟩)))
    · rw [hts]; exact .nil rfl rfl
    · rw [hts]; exact r1
  -- Zero.
  · obtain ⟨c1, c2, -⟩ := hl.2.1
    ev at c1 c2
    have hx := limb_zero.mp c2
    rw [ite_eq_right (not_not.mpr hx)] at hts
    rw [num_dec (k := 24) rfl (by omega), num_eq (by omega) (by omega)] at c1
    obtain ⟨r1, r2, r3, -⟩ := leaf_regs hl (l := [(.rdx, .bin .add .W64 (.var 21) (.lit 1)), (.rcx, .ptr 1 24), (.rax, .bin .add .W64 (.lit 18446744073709551592) (.var 22))]) (by decide +kernel)
    ev at r1 r2 r3
    refine .done _ (.inl (.inl ⟨σ', hl.2.2, B.step (bl' := []) G s1 k1 (fun b hb ↦ hb) hr1, by omega, hts, r1.trans ?_, r2.trans ?_, r3.trans ?_, s1.word (os := [192]) (by decide) (by decide) hs⟩))
    · word
    · word
    · rw [num_dec (k := 24) rfl (by omega)]; word
  -- The first term.
  · obtain ⟨c1, -⟩ := hl.2.1
    obtain ⟨w1, -⟩ := leaf_fws G.H rfl hl (l := [(480, .bin .add .W64 (.var 21) (.lit 1))]) (by decide +kernel)
    obtain ⟨r1, r2, r3, r4, r5, r6, -⟩ := leaf_regs hl (l := [(.rbx, .var 21), (.r15, .ptr 1 24), (.r12, .var 23), (.r13, .var 24), (.r14, .var 25), (.rdi, .lit 128)]) (by decide +kernel)
    ev at c1 w1 r1 r2 r3 r4 r5 r6
    have hx : X.t.coeffs[t] ≠ 0 := fun h ↦ c1 (limb_zero.mpr h)
    rw [ite_eq_left hx] at hts
    refine malloc_step G.H F.malloc F.libc k1 hl.2.2.1 (by rw [r6]; rfl) (by decide : 0 < 128) hr1 fun st2 σ2 own2 hown k2 a2 ↦ ?_
    have s2 := s1.trans (Stay.after a2) fun _ h ↦ h
    have b2 := s2.rbp.trans B.body.rbp
    have hpc2 : st2.pc = Host.addrOf (X.k + 122) := a2.pc.trans hl.2.2.2
    rcases hown with ⟨h0, rfl, why⟩ | ⟨h0, hal, rfl⟩
    · refine form_walk (A := linNullT) (vs := []) (rs := []) (bs := []) G k2 b2 wLinNull rfl trivial trivial hpc2 rfl ⟨h0, trivial⟩ trivial trivial trivial (fun _ h ↦ by cases h) rfl rfl ⟨rfl, trivial⟩ (Reaches.refl _)
        ⟨⟨0, [], depth X.c.m0 + 8, by omega, .inl ⟨by decide +kernel, fun st3 hl3 hr3 k3 s3 ↦ ?_⟩⟩, trivial⟩
      obtain ⟨q1, -⟩ := leaf_regs hl3 (l := [(.rdi, .lit 8)]) (by decide +kernel)
      have hx : RefusedExit st3 := refused_raw hl3.2.2.1 (by rw [show reg st3.data .rdi = 8#64 from q1]; decide) why
      exact .done _ (.inr (refused_of (form_sites _ (.head _)) rfl hx (hl.2.2.2 ▸ a2.answered (· = 0) h0 st3 hr3)))
    · have hk2 : KeptC X.c (depth X.c.m0) σ2 X.lines ((⟨4, reg st2.data .rax⟩ : VecHdr).block 32 ++ X.P.tabs ++ X.pv.block 1) st2.data := k2
      have hbm : (reg st2.data .rax, 128) ∈ (⟨4, reg st2.data .rax⟩ : VecHdr).block 32 := .head _
      have hbo : (reg st2.data .rax, 128) ∈ (⟨4, reg st2.data .rax⟩ : VecHdr).block 32 ++ X.P.tabs ++ X.pv.block 1 := .head _
      have hb0 : Buf st2.data.dmem ⟨4, reg st2.data .rax⟩ 4 linR [] := ⟨Nat.zero_le _, by show 8 * 4 * 4 < 2 ^ 63; decide, h0, hal 3 (by decide) (by decide), fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
      have g := fun {r v} (hc : calleeSaved r = true) (h : reg st1.data r = v) ↦ (a2.regs r hc).trans h
      generalize hp0 : reg st2.data .rax = p at *
      have key : ∀ (lf : Leaf) (st3 : MachineState), (regsAt lf.S [(.rdx, .var 25), (.r15, .var 24), (.rax, .ptr 1 0), (.r14, .lit 1)] && fwsAt linNewT lf.S [(704, .lit 4), (712, .ptr 1 0)] && wordsAt linNewT lf.S 1 [(0, .var 20), (8, .var 21), (16, .var 22), (24, .var 23)]) = true →
          lf.Holds (linNewT.envAt X.k (gh X.c [off p 0, BitVec.ofNat 64 t, limb X.t.coeffs[t] 0, limb X.t.coeffs[t] 1, limb X.t.coeffs[t] 2, off X.b.coeffs (24 * (t + 1)), BitVec.ofNat 64 (t + 1), off X.b.coeffs (24 * X.n)]) st2.data) X.k st3 →
          Reaches X.s0 st3 → KeptC X.c (depth X.c.m0) σ2 X.lines ((⟨4, p⟩ : VecHdr).block 32 ++ X.P.tabs ++ X.pv.block 1) st3.data →
          (∀ L, clearAll L [192] = true → clearAll L baseOs = true → Stay X.c L X.rest st2.data st3.data →
          (∀ i < 128, (i < 0 + 0 ∨ 0 + 32 ≤ i) → st3.data.dmem.get? (off p i) = st2.data.dmem.get? (off p i)) →
          ((st3.pc = Host.addrOf (X.k + 138) ∧ off X.b.coeffs (24 * (t + 1)) ≠ off X.b.coeffs (24 * X.n)) ∨
          (st3.pc = Host.addrOf (X.k + 185) ∧ off X.b.coeffs (24 * (t + 1)) = off X.b.coeffs (24 * X.n) ∧ X.n < 2 ^ 52 ∧ FW X.c st3.data 1408 4 ∧ FW X.c st3.data 544 p.toNat)) → LinNext X (t + 1) st3) := fun lf st3 ok hl hr3 k3 L hL hL2 s3 q3 hp ↦ by
        simp only [Bool.and_eq_true] at ok
        obtain ⟨r1, r2, r3, r4, -⟩ := leaf_regs hl ok.1.1
        obtain ⟨v1, v2, -⟩ := leaf_fws G.H rfl hl ok.1.2
        obtain ⟨w0, w1, w2, w3, -⟩ := leaf_words hl ok.2 (b := off p 0) (n := 32) rfl
        ev at r1 r2 r3 r4 v1 v2 w0 w1 w2 w3
        have s23 : Stay X.c _ X.rest st.data st3.data := s2.trans s3 rest_sub
        refine lin_next (v := ⟨4, p⟩) ht (B.step G s23 k3 (fun _ hx ↦ hx) hr3 ?_) ⟨v1, by rwa [off_zero] at v2⟩ ?_ (by show 0 < 4; decide) r1 r2 (r3.trans off_zero) (by rw [hts]; exact r4) (s23.word (os := [192]) ?_ (by decide) hs) hp
        · simp only [clearAll, List.append_nil, List.all_eq_true] at hL2 ⊢
          exact fun o ho ↦ by
            have h1 := hL2 o ho
            have h2 := List.all_eq_true.mp (by decide +kernel : clearAll [(480, 488)] baseOs = true) o ho
            simp only [clear, List.all_append, Bool.and_eq_true] at h1 h2 ⊢
            exact ⟨⟨h2.1, h1.1⟩, h1.2⟩
        · rw [hts]
          refine hb0.push (x := (t, X.t.coeffs[t])) (by show 0 < 4; decide) (fun i hi hx ↦ q3 i hi (by simp only [List.length_nil] at hx; omega)) fun j hj ↦ ?_
          interval_cases j
          exacts [at_place w0 rfl, at_place w1 rfl, at_place w2 rfl, at_place w3 rfl]
        · simp only [clearAll, List.append_nil, List.all_eq_true] at hL ⊢
          exact fun o ho ↦ by
            have h1 := hL o ho
            have h2 := List.all_eq_true.mp (by decide +kernel : clearAll [(480, 488)] [192] = true) o ho
            simp only [clear, List.all_append, Bool.and_eq_true] at h1 h2 ⊢
            exact ⟨⟨h2.1, h1.1⟩, h1.2⟩
      refine form_walk (A := linNewT) (vs := [off p 0, BitVec.ofNat 64 t, limb X.t.coeffs[t] 0, limb X.t.coeffs[t] 1, limb X.t.coeffs[t] 2, off X.b.coeffs (24 * (t + 1)), BitVec.ofNat 64 (t + 1), off X.b.coeffs (24 * X.n)])
        (rs := [(off p 0, 32)]) (bs := []) G hk2 b2 wLinNew rfl ⟨win_seen G hk2 hbo (by show 0 + 32 ≤ 128; decide) (by decide), trivial⟩ ⟨trivial, trivial⟩ hpc2 rfl
        ⟨by ev; exact hp0.trans off_zero.symm, g rfl r1, g rfl r3, g rfl r4, g rfl r5, (g rfl r2).trans (by word), trivial⟩ ⟨frame_in G.H rfl (.of ((Stay.after a2).word (os := [480]) rfl (.head _) w1) (by ev; exact congrArg BitVec.toNat (by word))),
          frame_in G.H rfl (.of (s2.word (os := [192]) (by decide) (.head _) hs) rfl), trivial⟩ trivial trivial (fun _ h ↦ by cases h) rfl rfl
        ⟨rfl, trivial, trivial, trivial⟩ a2.reach
        ⟨⟨0, [], depth X.c.m0 + 8, by omega, .inl ⟨by decide +kernel, fun st3 hl3 hr3 k3 s3 ↦ ?_⟩⟩,
          ⟨8, [(704, 728), (1408, 1416), (544, 552)], depth X.c.m0, by omega, .inr ⟨1, 0, 32, (p, 128), 0, 32, by decide +kernel, hbo, rfl, by show 0 + 32 ≤ 128; decide, le_rfl, fun st3 hl3 hr3 k3 s3 q3 ↦ ?_⟩⟩,
          ⟨8, [(704, 728)], depth X.c.m0, by omega, .inr ⟨1, 0, 32, (p, 128), 0, 32, by decide +kernel, hbo, rfl, by show 0 + 32 ≤ 128; decide, le_rfl, fun st3 hl3 hr3 k3 s3 q3 ↦ ?_⟩⟩, trivial⟩
      · obtain ⟨e1, -⟩ := hl3.2.1
        ev at e1
        exact absurd (off_zero.symm.trans e1) h0
      · obtain ⟨e1, -⟩ := hl3.2.1
        obtain ⟨z1, z2, -⟩ := leaf_fws G.H rfl hl3 (l := [(1408, .lit 4), (544, .ptr 1 0)]) (by decide +kernel)
        ev at e1 z1 z2
        rw [off_zero] at z2
        exact .done _ (.inl (.inr (key _ _ (by decide +kernel) hl3 hr3 k3 _ (by decide +kernel) (by decide +kernel) (s3 _ rest_sub (not_rest hk2 hbm)) q3 (.inr ⟨hl3.2.2, e1, by omega, z1, z2⟩))))
      · obtain ⟨e1, -⟩ := hl3.2.1
        ev at e1
        exact .done _ (.inl (.inr (key _ _ (by decide +kernel) hl3 hr3 k3 _ (by decide +kernel) (by decide +kernel) (s3 _ rest_sub (not_rest hk2 hbm)) q3 (.inl ⟨hl3.2.2, e1⟩))))

/-- **A coefficient, a term pushed before.** -/
theorem lin_turn (G : Good X) (F : Callees X Sm Sr) (C : LinLoop X t σ' v st) : Goes X (LinNext X (t + 1)) st := by
  obtain ⟨hpc, B, ht, hdr, hb, hpos, hdx, h15, hax, h14, hs⟩ := C
  have hk := B.kept G
  obtain ⟨-, -, hn, -⟩ := G.sizes
  obtain ⟨sc, wc⟩ := G.coef hk ht
  have hts := linOf_take_succ X.t.coeffs ht
  have hlen : (linOf (X.t.coeffs.take t)).length ≤ t := (linOf_length _).trans (by rw [List.length_take]; omega)
  have hsz := hb.size
  have hle := hb.le
  have stay : ∀ {st1 : MachineState} {L : List (Nat × Nat)}, Stay X.c L (v.block 32 ++ X.P.tabs ++ X.pv.block 1) st.data st1.data → Buf st1.data.dmem v 4 linR (linOf (X.t.coeffs.take t)) := fun s ↦
    hb.same fun b hx ↦ s.blocks.same (List.mem_append_left _ (List.mem_append_left _ hx)) le_rfl
  refine form_walk (A := linT) (vs := [off X.b.coeffs (24 * t), BitVec.ofNat 64 t, limb X.t.coeffs[t] 0, limb X.t.coeffs[t] 1, limb X.t.coeffs[t] 2, off X.b.coeffs (24 * X.n), v.cap, v.ptr, BitVec.ofNat 64 (linOf (X.t.coeffs.take t)).length])
    (rs := [(off X.b.coeffs (24 * t), 24)]) (bs := []) G hk B.body.rbp wLin rfl ⟨sc, trivial⟩ ⟨trivial, trivial⟩ hpc rfl
    ⟨h15.trans (add_ofInt_zero _).symm, hdx, hax, h14, trivial⟩ ⟨.of (wc 0 (by decide)) rfl, .of (wc 1 (by decide)) rfl, .of (wc 2 (by decide)) rfl, frame_in G.H rfl (.of hs rfl), frame_in G.H rfl (.of hdr.1 rfl), frame_in G.H rfl (.of hdr.2 rfl), trivial⟩
    trivial trivial (fun _ h ↦ by cases h) rfl rfl ⟨trivial, trivial, trivial, rfl, trivial⟩ B.reach
    ⟨⟨8, [(1408, 1416), (544, 552)], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, ⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩,
      ⟨8, [(384, 392), (480, 488)], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, ⟨0, [(384, 392), (480, 488)], depth X.c.m0 + 8, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, trivial⟩
  · obtain ⟨c1, c2, -⟩ := hl.2.1
    obtain ⟨w1, w2, -⟩ := leaf_fws G.H rfl hl (l := [(1408, .var 25), (544, .var 26)]) (by decide +kernel)
    obtain ⟨r1, r2, r3, r4, -⟩ := leaf_regs hl (l := [(.rdx, .bin .add .W64 (.var 20) (.lit 1)), (.r15, .ptr 1 24), (.rax, .var 26), (.r14, .var 27)]) (by decide +kernel)
    ev at c1 c2 w1 w2 r1 r2 r3 r4
    have e24 : off X.b.coeffs (24 * t) + 24#64 = off X.b.coeffs (24 * (t + 1)) := by word
    rw [e24] at c1 r2
    rw [ite_eq_right (not_not.mpr (limb_zero.mp c2)), List.append_nil] at hts
    exact .done _ (.inl (lin_next (v := v) ht (B.step G s1 k1 rest_sub hr1) (hdr.stay s1) (hts ▸ stay s1) hpos (r1.trans (by word)) r2 r3 (hts ▸ r4) (s1.word (os := [192]) (by decide) (.head _) hs) (.inr ⟨hl.2.2, c1, hn, w1, w2⟩)))
  · obtain ⟨c1, c2, -⟩ := hl.2.1
    obtain ⟨r1, r2, r3, r4, -⟩ := leaf_regs hl (l := [(.rdx, .bin .add .W64 (.var 20) (.lit 1)), (.r15, .ptr 1 24), (.rax, .var 26), (.r14, .var 27)]) (by decide +kernel)
    ev at c1 c2 r1 r2 r3 r4
    have e24 : off X.b.coeffs (24 * t) + 24#64 = off X.b.coeffs (24 * (t + 1)) := by word
    rw [e24] at c1 r2
    rw [ite_eq_right (not_not.mpr (limb_zero.mp c2)), List.append_nil] at hts
    exact .done _ (.inl (lin_next (v := v) ht (B.step G s1 k1 rest_sub hr1) (hdr.stay s1) (hts ▸ stay s1) hpos (r1.trans (by word)) r2 r3 (hts ▸ r4) (s1.word (os := [192]) (by decide) (.head _) hs) (.inl ⟨hl.2.2, c1⟩)))
  -- There is a place.
  · obtain ⟨c1, c2, -⟩ := hl.2.1
    obtain ⟨w1, w2, -⟩ := leaf_fws G.H rfl hl (l := [(384, .ptr 1 24), (480, .bin .add .W64 (.var 20) (.lit 1))]) (by decide +kernel)
    obtain ⟨r1, r2, r3, r4, r5, r6, -⟩ := leaf_regs hl (l := [(.r15, .var 20), (.rbx, .var 21), (.r12, .var 22), (.r13, .var 23), (.rax, .var 26), (.r14, .var 27)]) (by decide +kernel)
    ev at c1 c2 w1 w2 r1 r2 r3 r4 r5 r6
    refine lin_put G ⟨hl.2.2, B.step G s1 k1 rest_sub hr1, ht, fun h ↦ c2 (limb_zero.mpr h), hdr.stay s1, stay s1, Nat.lt_of_le_of_ne hle fun e ↦ c1 ?_, r1, ⟨r2, r3, r4⟩, r5, r6, s1.word (os := [192]) (by decide) (.head _) hs, ?_, ?_⟩
    · rw [e, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · rwa [show off X.b.coeffs (24 * t) + 24#64 = off X.b.coeffs (24 * (t + 1)) by word] at w1
    · rwa [show BitVec.ofNat 64 t + 1#64 = BitVec.ofNat 64 (t + 1) by word] at w2
  -- The buffer grows.
  · obtain ⟨c1, c2, -⟩ := hl.2.1
    obtain ⟨w1, w2, -⟩ := leaf_fws G.H rfl hl (l := [(384, .ptr 1 24), (480, .bin .add .W64 (.var 20) (.lit 1))]) (by decide +kernel)
    obtain ⟨r1, r2, r3, r4, r5, d1, d2, d3, d4, -⟩ := leaf_regs hl (l := [(.r15, .var 20), (.rbx, .var 21), (.r12, .var 22), (.r13, .var 23), (.r14, .var 27), (.rsi, .var 27), (.rdx, .lit 1), (.rcx, .lit 8), (.r8, .lit 32)]) (by decide +kernel)
    have d5 := tmpl_reg hl (show wLin.S3.reg .rdi = some (.ptr 0 712) by decide +kernel)
    have hc1 := c1
    ev at c1 c2 w1 w2 r1 r2 r3 r4 r5 d1 d2 d3 d4
    have hfull : (linOf (X.t.coeffs.take t)).length = v.cap.toNat := by
      rw [← c1, ofNat_word (by omega)]
    have h1 := hdr.stay s1
    refine reserve_vec_step (l1 := []) (l2 := X.P.tabs ++ X.pv.block 1) (v := v) (size := 32) (o := 704) (n := (linOf (X.t.coeffs.take t)).length) (k := 1) G.H F.lin F.rest (by rw [List.nil_append, ← List.append_assoc]; exact k1) hl.2.2.1
      (d5.trans (frame_ptr G.H rfl 704)) (by decide) h1.1 h1.2 (by rw [d1]; exact ofNat_word (by omega)) (by rw [d2]; rfl) (by rw [d3]; rfl) (by rw [d4]; rfl) hle (by omega) (by omega) hr1
      (fun st2 hr2 hab ↦ .inr (refused_sub reserve_sub hr1 hl.2.2.1 hr2 hab)) fun st2 σ2 v2 k2 a2 x1 x2 x3 x4 x5 x6 ↦ ?_
    rw [List.nil_append, ← List.append_assoc] at k2
    have s2 : Stay X.c _ X.rest st.data st2.data := s1.trans (Stay.after a2) rest_sub
    have g := fun {r v} (hc : calleeSaved r = true) (h : reg st1.data r = v) ↦ (a2.regs r hc).trans h
    have hpos2 : 0 < v2.cap.toNat := by omega
    have hb2 : Buf st2.data.dmem v2 4 linR (linOf (X.t.coeffs.take t)) :=
      (stay s1).grown le_rfl (by omega) x4 (ptr_ne (s := 32) k2 hpos2 fun b hx ↦ List.mem_append_left _ (List.mem_append_left _ hx)) x5 x6
    refine form_walk (A := linGrownT) (vs := [0, BitVec.ofNat 64 t, limb X.t.coeffs[t] 0, limb X.t.coeffs[t] 1, limb X.t.coeffs[t] 2, 0, 0, v2.ptr, BitVec.ofNat 64 (linOf (X.t.coeffs.take t)).length]) (rs := []) (bs := []) G k2 (s2.rbp.trans B.body.rbp) wLinGrown rfl trivial trivial
      (a2.pc.trans hl.2.2.2) rfl ⟨g rfl r1, g rfl r2, g rfl r3, g rfl r4, g rfl r5, trivial⟩ ⟨frame_in G.H rfl (.of x2 rfl), trivial⟩ trivial trivial (fun _ h ↦ by cases h) rfl rfl ⟨trivial, trivial⟩ a2.reach
      ⟨⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st3 hl3 hr3 k3 s3 ↦ ?_⟩⟩, trivial⟩
    obtain ⟨z1, z2, z3, z4, z5, z6, -⟩ := leaf_regs hl3 (l := [(.r15, .var 20), (.rbx, .var 21), (.r12, .var 22), (.r13, .var 23), (.rax, .var 26), (.r14, .var 27)]) (by decide +kernel)
    have s3' : Stay X.c _ X.rest st.data st3.data := s2.trans (s3.sub rest_sub) fun _ h ↦ h
    refine lin_put G ⟨hl3.2.2, B.step G s3' k3 (fun _ h ↦ h) hr3, ht, fun h ↦ c2 (limb_zero.mpr h), ⟨s3.word (os := [704]) rfl (.head _) x1, s3.word (os := [712]) rfl (.head _) x2⟩,
      hb2.same fun b hx ↦ s3.blocks.same (List.mem_append_left _ (List.mem_append_left _ hx)) le_rfl, by omega, z1, ⟨z2, z3, z4⟩, z5, z6, s3'.word (os := [192]) (by decide) (.head _) hs,
      (s3.word (os := [384]) rfl (.head _) ((Stay.after a2).word (os := [384]) rfl (.head _) ?_)), (s3.word (os := [480]) rfl (.head _) ((Stay.after a2).word (os := [480]) rfl (.head _) ?_))⟩
    · rwa [show off X.b.coeffs (24 * t) + 24#64 = off X.b.coeffs (24 * (t + 1)) by word] at w1
    · rwa [show BitVec.ofNat 64 t + 1#64 = BitVec.ofNat 64 (t + 1) by word] at w2

/-- **All coefficients**, from one of them on. -/
theorem lin_loop (G : Good X) (F : Callees X Sm Sr) (C : LinLoop X t σ' v st) : Goes X (fun st' ↦ ∃ σ' v, LinDone X σ' v st') st :=
  (loop_down (Inv := fun n st ↦ ∃ t σ' v, n = X.n - t ∧ LinLoop X t σ' v st) (fun n st ⟨t, σ', v, hn, C⟩ ↦ (lin_turn G F C).mono fun _ hx ↦ by
    rcases hx with (⟨σ2, v2, C2⟩ | hx) | hx
    · exact .inl ⟨X.n - (t + 1), by have := C.lt; omega, t + 1, σ2, v2, rfl, C2⟩
    · exact .inr (.inl hx)
    · exact .inr (.inr hx)) (X.n - t) st ⟨t, σ', v, rfl, C⟩)

theorem lin_start (G : Good X) (F : Callees X Sm Sr) (C : LinStart X t σ' st) : Goes X (fun st' ↦ ∃ σ' v, LinDone X σ' v st') st :=
  (loop_down (Inv := fun n st ↦ ∃ t σ', n = X.n - t ∧ LinStart X t σ' st) (Q := fun st' ↦ (∃ t, LinNext X t st') ∨ TableRefused X.k X.s0 st') (fun n st ⟨t, σ', hn, C⟩ ↦ (zero_turn G F C).mono fun _ hx ↦ by
    rcases hx with (⟨σ2, C2⟩ | hx) | hx
    · exact .inl ⟨X.n - (t + 1), by have := C.lt; omega, t + 1, σ2, rfl, C2⟩
    · exact .inr (.inl ⟨_, hx⟩)
    · exact .inr (.inr hx)) (X.n - t) st ⟨t, σ', rfl, C⟩).bind fun st' hx ↦ by
    rcases hx with ⟨t, ⟨σ2, v2, C2⟩ | hx⟩ | hx
    · exact lin_loop G F C2
    · exact .done _ (.inl hx)
    · exact .done _ (.inr hx)

/-- **The linear part** (84 to 185). -/
public theorem lin_part (G : Good X) (F : Callees X Sm Sr) {m : MachineData} (C : FormCut X.c X.i σ' X.lines X.P X.pv m) (hst : st = ⟨m, Host.addrOf (X.k + 84)⟩) (hr : Reaches X.s0 st) : Goes X (fun st' ↦ ∃ σ' v, LinDone X σ' v st') st := by
  subst hst
  have hk : KeptC X.c (depth X.c.m0) σ' X.lines ([] ++ X.P.tabs ++ X.pv.block 1) m := C.body.keptC G.H
  obtain ⟨-, hn0, hn, -⟩ := G.sizes
  have hi := G.lt
  obtain ⟨⟨c0, -⟩, -, -, -, c4⟩ := G.at
  obtain ⟨cap, -, v1, v2, -⟩ := c0
  refine form_walk (A := headT) (vs := [X.recd, BitVec.ofNat 64 X.i, reg X.c.m0 .rsi, X.b.coeffs, BitVec.ofNat 64 X.n, BitVec.ofNat 64 X.t.tau]) (rs := [(X.recd, 96)]) (bs := []) G hk C.body.rbp wHead rfl ⟨(G.recd_seen hk).1, trivial⟩ ⟨trivial, trivial⟩ rfl rfl
    ⟨C.rdx, trivial⟩ ⟨frame_in G.H rfl (.of C.inputs rfl), ?_, G.recd_word hk v2 (by decide), G.recd_word hk c4 (by decide), trivial⟩ trivial ⟨?_, trivial⟩ (fun _ h ↦ by cases h) rfl rfl ⟨trivial, trivial, trivial⟩ hr
    ⟨⟨8, [(192, 200), (1376, 1384), (352, 360), (680, 688), (320, 328), (1088, 1096), (1408, 1416), (544, 552)], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩,
      ⟨8, [(192, 200), (1376, 1384), (352, 360), (680, 688), (320, 328), (1088, 1096)], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, trivial⟩
  · have := G.recd_word hk v1 (by decide)
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  · ev
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, num_shl]
    exact off_congr (by omega)
  · obtain ⟨c1, -⟩ := hl.2.1
    ev at c1
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, num_eq (by omega) (by omega)] at c1
    omega
  · obtain ⟨w1, w2, w3, w4, w5, -⟩ := leaf_fws G.H rfl hl (l := [(192, .bin .add .W64 (.var 22) (.bin .add .W64 (.bin .mul .W64 (.var 23) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.var 23) (.lit 8)) (.lit 2)))), (352, .var 23), (680, .var 24),
      (320, .bin .add .W64 (.var 21) (.bin .shl .W64 (.bin .add .W64 (.var 20) (.bin .mul .W64 (.var 20) (.lit 2))) (.lit 5))), (1088, .var 20)]) (by decide +kernel)
    obtain ⟨r1, r2, r3, -⟩ := leaf_regs hl (l := [(.rdx, .lit 0), (.rcx, .var 22), (.rax, .bin .add .W64 (.bin .mul .W64 (.var 23) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.var 23) (.lit 8)) (.lit 2)))]) (by decide +kernel)
    ev at w1 w2 w3 w4 w5 r1 r2 r3
    have e24 : BitVec.ofNat 64 X.n * BitVec.ofNat 64 8 + BitVec.ofNat 64 X.n * BitVec.ofNat 64 8 * BitVec.ofNat 64 2 = BitVec.ofNat 64 (24 * X.n) := by word
    rw [e24] at w1 r3
    have w := fun {o v : Nat} (ho : o ∈ baseOs.take 21) (h : FW X.c m o v) ↦ s1.word (os := baseOs.take 21) (by decide +kernel) ho h
    have B : Bld X σ' [] st1 := by
      refine ⟨C.body.stay G.he G.H s1 k1 fun b hx ↦ rest_sub _ (List.mem_append_right _ hx), ⟨⟨w (by decide) C.words0.n, w (by decide) C.words0.ps, w (by decide) C.words0.out⟩, ⟨w (by decide) C.zeta.ptr, w (by decide) C.zeta.len⟩,
        ⟨w (by decide) C.buf.1, w (by decide) C.buf.2.1, w (by decide) C.buf.2.2⟩, w (by decide) C.inputs, fun j hj ↦ w ?_ (C.four j hj), fun j hj ↦ w ?_ (C.sign j hj), fun j hj ↦ w ?_ (C.eight j hj),
        tables_stay C.tables (by rw [List.length_take]; omega) s1 fun b hx ↦ rest_sub _ (List.mem_append_left _ hx), ?_, ?_, ?_, ?_⟩, hr1⟩
      · interval_cases j <;> decide
      · interval_cases j <;> decide
      · interval_cases j <;> decide
      · rwa [ofNat_word (by omega)] at w5
      · rwa [show reg X.c.m0 .rsi + (BitVec.ofNat 64 X.i + BitVec.ofNat 64 X.i * BitVec.ofNat 64 2) <<< 5 = X.recd by rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, num_shl]; exact off_congr (by omega)] at w4
      · rwa [ofNat_word c4.1] at w3
      · rwa [ofNat_word (by omega)] at w2
    refine lin_start G F (t := 0) (σ' := σ') ⟨hl.2.2, B, hn0, rfl, r1, r2.trans off_zero.symm, r3.trans (by word), w1⟩

#guard_axioms lin_part

end

end ProverAsm.Bus.X64.Table.Prove.Form
