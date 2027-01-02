import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.Spans
import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.WalksCol
import ProverAsm.Heavy

/-!
# The columns: the loop over the 210 slices

`Made.buf`: from 4579 to 4625, where the loop starts: the buffer of the slices. `col_one`: column `i`, a slice of the stack for a placed column or for a slot of `q_keccak`, an empty one for another. `col_from`: the loop, to 4661.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.Cut ProverX64V3Clmul.Shim.ProveJoin.BusTables ProverX64V3Clmul.Shim.ProveJoin.Rows
open ProverAsm.Bus.X64.BodyKit hiding FrSame After FrSame.trans FrSame.mono callee_step rt_step pure_step malloc_step free_step
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Protocol.Verifier (Placement)

set_option linter.unusedSectionVars false
set_option maxRecDepth 4000

/-- The slice of column `i`: in the stack `q`, at the slot's place or at the column's, or none. -/
def colV (P : List (Option Placement)) (qk tau : Nat) (q : BitVec 64) (i : Nat) : BitVec 64 × Nat := match slotOf i with
  | some s => (q + BitVec.ofNat 64 (8 * (qk + s * 2 ^ tau)), 2 ^ tau)
  | none => match P.getD i none with
    | none => (8, 0)
    | some p => (q + BitVec.ofNat 64 (8 * p.index), 2 ^ p.variableCount)

/-- The first `n` slices in the buffer `sl`. -/
def SliceL (d : DataMem) (sl : BitVec 64) (V : Nat → BitVec 64 × Nat) (n : Nat) : Prop := ∀ j < n, WordAt d (sl + BitVec.ofNat 64 (16 * j)) 8 (V j).1.toNat ∧ WordAt d (sl + BitVec.ofNat 64 (16 * j + 8)) 8 (V j).2

theorem SliceL.keep {d d' : DataMem} {sl : BitVec 64} {V : Nat → BitVec 64 × Nat} {n : Nat} (h : SliceL d sl V n) (hs : ∀ i < 16 * n, d'.get? (sl + BitVec.ofNat 64 i) = d.get? (sl + BitVec.ofNat 64 i)) : SliceL d' sl V n := fun j hj ↦
  ⟨word_move (h j hj).1 fun i hi ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hs _ (by omega), word_move (h j hj).2 fun i hi ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hs _ (by omega)⟩

theorem slot_small : ∀ i < 210, ∀ s, slotOf i = some s → s < 64 := by
  have h : ∀ i < 210, (slotOf i).all (· < 64) = true := by decide
  intro i hi s hs
  have := h i hi
  rw [hs] at this
  exact of_decide_eq_true this

theorem lim_col : ∀ i < 210, ∀ p < 2, BusTables.limOk 16 (eCol i p) = true ∧ ((eCol i p).all fun e ↦ e.words.all fun w ↦ !Nat.beq w.r 0 || Nat.ble 8 w.off) = true := by decide +kernel

theorem count_nat : ∀ y < 64, shiftCount .W64 (BitVec.ofNat 64 y) = y := by decide
theorem byte_count : ∀ v < 64, UnOp.apply (.zext .W8) .W32 (UnOp.apply (.bytes 0 1) .W64 (BitVec.ofNat 64 v)) = BitVec.ofNat 64 v := by decide
theorem low_count : ∀ v < 64, BinOp.and.apply .W32 (BitVec.ofNat 64 v) 63#64 = BitVec.ofNat 64 v := by decide

theorem shl_nat (x : Nat) {y : Nat} (hy : y < 64) : BinOp.shl.apply .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = BitVec.ofNat 64 (x * 2 ^ y) := by
  show BitVec.setWidth 64 (BitVec.setWidth 64 (BitVec.ofNat 64 x) <<< shiftCount .W64 (BitVec.ofNat 64 y)) = _
  rw [count_nat y hy, BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 y = BitVec.ofNat 64 (2 ^ y) from BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_twoPow, BitVec.toNat_ofNat]), ← BitVec.ofNat_mul]

section
variable [Host] {E : Env}
/-- The length of a placed column. -/
theorem plen_eval {v : Nat} (h : (Sym.var 25).eval E = BitVec.ofNat 64 v) (hv : v < 64) : plen.eval E = BitVec.ofNat 64 (2 ^ v) := by
  show BinOp.shl.apply .W64 1#64 (UnOp.apply (.zext .W8) .W32 (UnOp.apply (.bytes 0 1) .W64 ((Sym.var 25).eval E))) = _
  rw [h, byte_count v hv, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, shl_nat 1 hv, Nat.one_mul]

/-- The place of a slot. -/
theorem slot_eval {s qk tau : Nat} (h1 : (Sym.var 24).eval E = BitVec.ofNat 64 qk) (h2 : (Sym.var 22).eval E = BitVec.ofNat 64 tau) (ht : tau < 64) : (slotAt s).eval E = BitVec.ofNat 64 (qk + s * 2 ^ tau) := by
  refine (bv_add64 _ _).trans ?_
  rw [h1, show (Sym.bin .shl .W64 (BusInputs.L s) (.var 22)).eval E = BinOp.shl.apply .W64 (BitVec.ofNat 64 s) ((Sym.var 22).eval E) from rfl, h2, shl_nat s ht, BitVec.ofNat_add]

/-- An address in the stack. -/
theorem addr_eval {q : BitVec 64} {x : Sym} {n : Nat} (h1 : (Sym.var 20).eval E = q) (h2 : x.eval E = BitVec.ofNat 64 n) : (ad (.var 20) (ml x 8)).eval E = q + BitVec.ofNat 64 (8 * n) := by
  refine (bv_add64 _ _).trans ?_
  rw [h1, show (ml x 8).eval E = BinOp.mul.apply .W64 (x.eval E) (BitVec.ofNat 64 8) from rfl, h2, mul_nat, Nat.mul_comm]

theorem leB_iff {u v : Sym} {t : Bool} (h : (leB u v).eval E = t) : t = true ↔ (u.eval E).toNat ≤ (v.eval E).toNat := by
  have h' : ((SBool.cmp .ult .W64 u v).eval E || (SBool.cmp .eq .W64 u v).eval E) = t := h
  have h1 := ult_iff (E := E) (u := u) (v := v) rfl
  have h2 : (SBool.cmp .eq .W64 u v).eval E = true ↔ u.eval E = v.eval E := bv_eq64 rfl
  rw [← h', Bool.or_eq_true, h1, h2, ← BitVec.toNat_inj]
  omega

theorem sub_eval {u v : Sym} {x y : Nat} (h1 : u.eval E = BitVec.ofNat 64 x) (h2 : v.eval E = BitVec.ofNat 64 y) (h : y ≤ x) (hx : x < 2 ^ 64) : (Sym.bin .sub .W64 u v).eval E = BitVec.ofNat 64 (x - y) := by
  show BinOp.sub.apply .W64 (u.eval E) (v.eval E) = _
  rw [h1, h2, sub_nat h hx]
end

/-- What the walk at column `i` reads its symbols by: `v`, `w` are the words of the column's placement. -/
abbrev colEnv [Host] (m0 : MachineData) (pl q sl : BitVec 64) (len tau qk i p : Nat) (v w : BitVec 64) (st : MachineState) (k : Nat) : Env :=
  (cCol i p).envAt k (BusTables.ghosts m0 [0, 0, q, BitVec.ofNat 64 len, BitVec.ofNat 64 tau, BitVec.ofNat 64 (2 ^ tau), BitVec.ofNat 64 qk, v, w, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, sl + BitVec.ofNat 64 (16 * i), pl + BitVec.ofNat 64 (24 * i)]) st.data

/-- The stretch's blocks in the loop over the columns. -/
abbrev colXs (sl sp q0 q1 q2 : BitVec 64) : List (BitVec 64 × Nat) := (sl, 3360) :: (sp, 96) :: ownXs q0 q1 q2
abbrev colWs (sl sp q0 q1 q2 : BitVec 64) : List (Nat × Nat) := (120, sl.toNat) :: (144, 210) :: (96, sp.toNat) :: vecs1264 q0 q1 q2

/-- **The code at column `i`**, at directive 4625. -/
structure AtCol [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks W : List (BitVec 64 × Nat)) (m0 : MachineData) (lines' : Nat → BitVec 64 × Nat) (own0 : List (BitVec 64 × Nat)) (d0 : DataMem) (s0 : MachineState)
    (pl q : BitVec 64) (len tau qk : Nat) (P : List (Option Placement)) (sl sp q0 q1 q2 : BitVec 64) (σ' : RtState) (own : List (BitVec 64 × Nat)) (i : Nat) (st : MachineState) : Prop where
  made : Made rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0 (colXs sl sp q0 q1 q2) (ownOs q0 q1 q2) (colWs sl sp q0 q1 q2) 2936 σ' own st
  spans : SpanTo st.data.dmem sp 12
  slices : SliceL st.data.dmem sl (colV P qk tau q) i
  r8 : reg st.data .r8 = 1#64
  r9 : reg st.data .r9 = q
  r11 : reg st.data .r11 = BitVec.ofNat 64 len
  r12 : reg st.data .r12 = BitVec.ofNat 64 tau
  rbx : reg st.data .rbx = BitVec.ofNat 64 (2 ^ tau)
  r15 : reg st.data .r15 = BitVec.ofNat 64 qk
  rbp : reg st.data .rbp = BitVec.ofNat 64 i
  r10 : reg st.data .r10 = sl + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 8
  r14 : reg st.data .r14 = pl + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 16

section
variable [Host] {pl q sl sp q0 q1 q2 : BitVec 64} {len tau qk : Nat} {P : List (Option Placement)} {rt : Runtime} {S Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own own'' own0 Xs Xs' Ys : List (BitVec 64 × Nat)} {d0 : DataMem} {k tc f f' : Nat} {s0 st st' : MachineState} {R : MachineState → Prop} {ws ws' : List (Nat × Nat)}

local notation "Now" => Nw rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0
local notation "Md" => Made rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0
local notation "AtC" => AtCol rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0 pl q len tau qk P sl sp q0 q1 q2
local notation "Env1" => colEnv m0 pl q sl len tau qk

variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

/-- A block of the start is as at the start. -/
theorem Nw.same0 (N : Now f Xs σ' own st) {b : BitVec 64 × Nat} (hb : b ∈ own0) {o n v : Nat} (ho : o + n ≤ b.2) (h : WordAt d0 (b.1 + BitVec.ofNat 64 o) n v) : WordAt st.data.dmem (b.1 + BitVec.ofNat 64 o) n v :=
  word_move h fun i hi ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact N.blocks b hb _ (inRange_lt' (by omega))

/-- **The walk at column `i`**, with the tag `p` and the words `v`, `w` of its placement; what each leaf has to do is left. -/
theorem col_go (hpl : Placed peCode k) (D : PlAt m0 own0 d0 pl q len tau P qk) {i p : Nat} (hi : i < 210) (hp : p < 2) {v w : BitVec 64} (A : AtC σ' own i st) (hpc : st.pc = Host.addrOf (k + 4625))
    (w0 : WordAt st.data.dmem (pl + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 0) 1 (BitVec.ofNat 64 p).toNat) (w1 : WordAt st.data.dmem (pl + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 8) 8 v.toNat) (w2 : WordAt st.data.dmem (pl + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 16) 8 w.toNat)
    (cont : AllOf (fun e ↦ ∀ st', Got S m0 [(sl + BitVec.ofNat 64 (16 * i), 16), (pl + BitVec.ofNat 64 (24 * i), 24)] (Env1 i p v w st k) k e st.data.dmem s0 st' → KeptAt rt S σ T pool wp tb cell sc (2944 - e.o) blocks W m0 σ' lines' own st'.data → Eventually (step1 Host.exe) R st') (eCol i p)) : Eventually (step1 Host.exe) R st := by
  have N := A.made.now
  obtain ⟨z, hz, hz2⟩ := D.block
  have ms : (sl, 3360) ∈ own := N.mem _ (by simp)
  have mp : (pl, z) ∈ own := N.mem _ (List.mem_append_right _ hz)
  have hne : (sl, 3360) ≠ (pl, z) := fun e ↦ (List.nodup_append.mp N.nd).2.2 _ List.mem_cons_self _ hz e
  have s1 := mid_seen H N.kept (u := 16 * i) (n := 16) ms (by omega) (by omega)
  have s2 := mid_seen H N.kept (u := 24 * i) (n := 24) mp (by omega) (by omega)
  have i1 := (inRange_part (own_live N.kept ms).2.1 (show 16 * i + 16 ≤ _ by simp only; omega) (by omega)).2
  have i2 := (inRange_part (own_live N.kept mp).2.1 (show 24 * i + 24 ≤ _ by simp only; omega) (by omega)).2
  refine go H hpl N.kept (okCol hi hp) [0, 0, q, BitVec.ofNat 64 len, BitVec.ofNat 64 tau, BitVec.ofNat 64 (2 ^ tau), BitVec.ofNat 64 qk, v, w, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, sl + BitVec.ofNat 64 (16 * i), pl + BitVec.ofNat 64 (24 * i)] 16 (lim_col i hi p hp).1 rfl hpc (fun r hr ↦ ?_) ?_
    (.inr ⟨_, rfl, Nat.le_refl _, fun x hx ↦ ⟨_, ms, i1 x hx⟩⟩) N.reach ⟨A.r8, A.r9, A.r11, A.r12, A.rbx, A.r15, A.rbp, A.r10.trans (by exact (ptr_eval (p := sl + BitVec.ofNat 64 (16 * i)) _ 1 8 rfl).symm), A.r14.trans (by exact (ptr_eval (p := pl + BitVec.ofNat 64 (24 * i)) _ 2 16 rfl).symm), trivial⟩
    ⟨w0, w1, w2, word_ofNat (A.made.ws (144, 210) (by simp)), trivial⟩ rfl trivial trivial trivial ?_ (lim_col i hi p hp).2 cont
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact s1
    · rw [List.mem_singleton.mp hr]; exact s2
  · refine List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩
    rw [List.mem_singleton.mp hr]
    exact parts_apart N.kept ms mp hne s1 s2 i1 i2
  · unfold eCol
    split
    · exact ⟨trivial, trivial, trivial, trivial⟩
    · split
      · exact ⟨trivial, trivial⟩
      · exact ⟨rfl, trivial, trivial, trivial⟩

/-- **After a column's leaf**: the state at the next one. -/
theorem col_next {i p : Nat} (hi : i < 210) {v w : BitVec 64} (A : AtC σ' own i st) {a b : Sym} {c : List (SBool × Bool)} (G : Got S m0 [(sl + BitVec.ofNat 64 (16 * i), 16), (pl + BitVec.ofNat 64 (24 * i), 24)] (Env1 i p v w st k) k (colN i a b c) st.data.dmem s0 st')
    (hk : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st'.data) (ha : a.eval (Env1 i p v w st k) = (colV P qk tau q i).1) (hb : b.eval (Env1 i p v w st k) = BitVec.ofNat 64 (colV P qk tau q i).2) (hs : (colV P qk tau q i).2 < 2 ^ 64) :
    AtC σ' own (i + 1) st' ∧ st'.pc = Host.addrOf (k + if i = 209 then 4661 else 4625) := by
  have N := A.made.now
  obtain ⟨N1, o1, o2⟩ := N.write H (b := (sl, 3360)) (a := sl + BitVec.ofNat 64 (16 * i)) (z := 16) (lo := 0) (hi := 16) (u := 16 * i) G hk (by simp) rfl rfl (by simp only; omega) rfl rfl
  have hn := List.nodup_cons.mp N.nd
  have o3 : ∀ c ∈ (sp, 96) :: ownXs q0 q1 q2, ∀ x, InRange c.1 c.2 x → st'.data.dmem.get? x = st.data.dmem.get? x := fun c hc ↦ o1 c (List.mem_append_left _ (List.mem_cons_of_mem _ hc)) fun e ↦ hn.1 (List.mem_append_left _ (e ▸ hc))
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, -⟩ := G.regs
  obtain ⟨x1, x2, -⟩ := G.words
  have e1 : (Env1 i p v w st k).base 1 = sl + BitVec.ofNat 64 (16 * i) := Env.base_eq rfl
  refine ⟨⟨⟨N1, fun t ht ↦ ⟨(A.made.mine t ht).1, (A.made.mine t ht).2.keep (Nat.le_refl _) (o3 (t.1, 24 * t.2.2) ?_)⟩, A.made.ws.keep (L := []) (G.frame.mono rfl) rfl⟩, A.spans.keep fun x hx ↦ o3 (sp, 96) (by simp) _ (inRange_lt' (by simp only; omega)), fun j hj ↦ ?_, g1, g2, g3, g4, g5, g6, g7, ?_, ?_⟩, G.pc⟩
  · simp only [ownOs, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> simp
  · by_cases hx : j < i
    · exact (A.slices.keep fun x hx ↦ o2 x (by simp only; omega) (.inl (by omega))) j hx
    · obtain rfl : j = i := by omega
      have y1 : WordAt st'.data.dmem ((Env1 j p v w st k).base 1 + BitVec.ofNat 64 0) 8 (a.eval (Env1 j p v w st k)).toNat := x1
      have y2 : WordAt st'.data.dmem ((Env1 j p v w st k).base 1 + BitVec.ofNat 64 8) 8 (b.eval (Env1 j p v w st k)).toNat := x2
      rw [e1, ha] at y1
      rw [e1, hb, ofNat_lt hs] at y2
      refine ⟨word_zero.mp y1, ?_⟩
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      exact y2
  · refine (g8.trans (by exact ptr_eval (p := sl + BitVec.ofNat 64 (16 * i)) _ 1 24 rfl)).trans ?_
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
  · refine (g9.trans (by exact ptr_eval (p := pl + BitVec.ofNat 64 (24 * i)) _ 2 40 rfl)).trans ?_
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2

/-- **Column `i`.** -/
theorem col_one (hpl : Placed peCode k) (D : PlAt m0 own0 d0 pl q len tau P qk) {i : Nat} (hi : i < 210) (A : AtC σ' own i st) (hpc : st.pc = Host.addrOf (k + 4625))
    (next : ∀ st', AtC σ' own (i + 1) st' → st'.pc = Host.addrOf (k + if i = 209 then 4661 else 4625) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have N := A.made.now
  obtain ⟨z, hz, hz2⟩ := D.block
  have hlen := D.small
  have tp := Nat.two_pow_pos tau
  have mp : (pl, z) ∈ own := N.mem _ (List.mem_append_right _ hz)
  have s2 := mid_seen H N.kept (u := 24 * i) (n := 24) mp (by omega) (by omega)
  have any : ∀ o, o + 8 ≤ 24 → ∃ v : BitVec 64, WordAt st.data.dmem (pl + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 o) 8 v.toNat := fun o ho ↦
    ⟨_, word_ofNat (v := wordOf st.data.dmem (pl + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 o) 8) ⟨fun x hx ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact s2.map (o + x) (by simp only; omega), rfl⟩⟩
  have old : ∀ {o n v : Nat}, 24 * i + o + n ≤ 5040 → WordAt d0 (pl + BitVec.ofNat 64 (24 * i + o)) n v → WordAt st.data.dmem (pl + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 o) n v := fun {o n v} ho h ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact N.same0 H hz (by simp only; omega) h
  have hE := D.entry i hi
  have tag : ∃ p < 2, WordAt st.data.dmem (pl + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 0) 1 (BitVec.ofNat 64 p).toNat ∧ (P.getD i none = none → p = 0) ∧ ∀ x, P.getD i none = some x → p = 1 := by
    cases hP : P.getD i none with
    | none =>
      rw [hP] at hE
      exact ⟨0, by omega, word_byte (old (by omega) hE) (by omega), fun _ ↦ rfl, fun x h ↦ by cases h⟩
    | some x =>
      rw [hP] at hE
      exact ⟨1, by omega, word_byte (old (by omega) hE.1) (by omega), fun h ↦ (by cases h), fun _ _ ↦ rfl⟩
  obtain ⟨p, hp, w0, t0, t1⟩ := tag
  have rf : ∀ {x : Nat}, x ≤ len → (BitVec.ofNat 64 x).toNat = x := fun h ↦ ofNat_lt (by omega)
  cases hs : slotOf i with
  | some s =>
    have hf := D.slots s (slot_small i hi s hs)
    obtain ⟨v, w1⟩ := any 8 (by omega)
    obtain ⟨w, w2⟩ := any 16 (by omega)
    refine col_go H hpl D hi hp A hpc w0 w1 w2 ?_
    have es := slot_eval (E := Env1 i p v w st k) (s := s) (qk := qk) (tau := tau) rfl rfl D.tau
    have er := sub_eval (E := Env1 i p v w st k) (u := .var 21) rfl es (x := len) (by omega) (by omega)
    have h2 : (colV P qk tau q i) = (q + BitVec.ofNat 64 (8 * (qk + s * 2 ^ tau)), 2 ^ tau) := by unfold colV; rw [hs]
    unfold eCol
    rw [hs]
    refine ⟨fun st1 G _ ↦ ?_, fun st1 G _ ↦ ?_, fun st1 G k1 ↦ ?_, trivial⟩
    · have := (ult_iff G.conds.1).mp rfl
      rw [es, rf (by omega), show (Sym.var 21).eval _ = BitVec.ofNat 64 len from rfl, rf (Nat.le_refl _)] at this
      omega
    · have := (isG_iff G.conds.1).mp rfl
      rw [er, rf (by omega), show (Sym.var 23).eval _ = BitVec.ofNat 64 (2 ^ tau) from rfl, rf (by omega)] at this
      omega
    · obtain ⟨A1, p1⟩ := col_next H hi A G k1 (by rw [h2]; exact addr_eval rfl es) (by rw [h2]; rfl) (by rw [h2]; simp only; omega)
      exact next st1 A1 p1
  | none =>
    cases hP : P.getD i none with
    | none =>
      obtain ⟨v, w1⟩ := any 8 (by omega)
      obtain ⟨w, w2⟩ := any 16 (by omega)
      refine col_go H hpl D hi hp A hpc w0 w1 w2 ?_
      have h2 : (colV P qk tau q i) = (8, 0) := by unfold colV; rw [hs]; simp only [hP]
      unfold eCol
      rw [hs, t0 hP]
      refine ⟨fun st1 G k1 ↦ ?_, trivial⟩
      obtain ⟨A1, p1⟩ := col_next H hi A G k1 (by rw [h2]; rfl) (by rw [h2]; rfl) (by rw [h2]; decide)
      exact next st1 A1 p1
    | some x =>
      rw [hP] at hE
      obtain rfl := t1 x hP
      have hf := D.fits i hi x hP
      have xp := Nat.two_pow_pos x.variableCount
      have hv : x.variableCount < 64 := by
        by_contra hc
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 64 ≤ x.variableCount by omega)
        omega
      refine col_go H hpl D hi hp A hpc w0 (word_ofNat (old (by omega) hE.2.1)) (word_ofNat (old (by omega) hE.2.2)) ?_
      have ep := plen_eval (E := Env1 i 1 (BitVec.ofNat 64 x.variableCount) (BitVec.ofNat 64 x.index) st k) rfl hv
      have er := sub_eval (E := Env1 i 1 (BitVec.ofNat 64 x.variableCount) (BitVec.ofNat 64 x.index) st k) (u := .var 21) (v := .var 26) rfl rfl (x := len) (by omega) (by omega)
      have h2 : (colV P qk tau q i) = (q + BitVec.ofNat 64 (8 * x.index), 2 ^ x.variableCount) := by unfold colV; rw [hs]; simp only [hP]
      unfold eCol
      rw [hs]
      refine ⟨fun st1 G _ ↦ ?_, fun st1 G k1 ↦ ?_, fun st1 G _ ↦ ?_, trivial⟩
      · have := (ult_iff G.conds.1).mp rfl
        rw [show (Sym.var 21).eval _ = BitVec.ofNat 64 len from rfl, rf (Nat.le_refl _), show (Sym.var 26).eval _ = BitVec.ofNat 64 x.index from rfl, rf (by omega)] at this
        omega
      · obtain ⟨A1, p1⟩ := col_next H hi A G k1 (by rw [h2]; exact addr_eval rfl rfl) (by rw [h2]; exact ep) (by rw [h2]; simp only; omega)
        exact next st1 A1 p1
      · refine absurd ((leB_iff G.conds.1).mpr ?_) (by decide)
        rw [ep, er, rf (by omega), rf (by omega)]
        omega

/-- **The columns from `i` on.** -/
theorem col_from (hpl : Placed peCode k) (D : PlAt m0 own0 d0 pl q len tau P qk) (cont : ∀ st', AtC σ' own 210 st' → st'.pc = Host.addrOf (k + 4661) → Eventually (step1 Host.exe) R st') : ∀ n i st, n + i + 1 = 210 → AtC σ' own i st → st.pc = Host.addrOf (k + 4625) → Eventually (step1 Host.exe) R st
  | 0, i, st, hi, A, hpc => col_one H hpl D (by omega) A hpc fun st' A' p' ↦ by
    obtain rfl : i = 209 := by omega
    rw [ite_eq_left rfl] at p'
    exact cont st' A' p'
  | n + 1, i, st, hi, A, hpc => col_one H hpl D (by omega) A hpc fun st' A' p' ↦ by
    rw [ite_eq_right (by omega)] at p'
    exact col_from hpl D cont n (i + 1) st' (by omega) A' p'

end

#guard_axioms col_from

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
