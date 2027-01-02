module

public import ProverAsm.Bus.X64.Table.Prove.Msg.AccLoop
public import ProverAsm.Bus.X64.Table.Prove.Msg.Meet
public import ProverAsm.Bus.X64.Table.Prove.Msg.UpWalks
import all ProverAsm.Bus.X64.Table.Prove.Msg.UpWalks
import all ProverAsm.Bus.X64.Table.Prove.Msg.AccWalks
import ProverAsm.Bus.X64.Table.Prove.Msg.AccValue
import ProverAsm.Bus.X64.Table.Prove.Msg.Job
import ProverAsm.Bus.X64.Table.Prove.Msg.Facts
import ProverAsm.Bus.X64.Table.Prove.Ceil
import ProverAsm.Bus.X64.Table.Prove.Msg.Join
import ProverAsm.Bus.X64.Table.Prove.Bind.Large.Free
import all ProverAsm.Bus.X64.Table.Prove.Bind.Large.Free
import ProverAsm.Bus.X64.Table.Prove.Send.Proof
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Heavy

/-!
# A table's first active round: the slots are freed, and the right sides (2595 to 2691)

- `Tail`: the state is built, in its buffer; the thread holds the linear part and `xb` besides. `Tail.stay`, `Tail.drop`: across a step, and a call of `free`.
- `SumsOf`: what the nine groups of words mean. `up_free`: the sums are in place and the slots freed. `Drop`: the loop that frees the right sides, `t` of them freed. `drop_all`.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Msg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Mle (F192.ofE)
open ProverAsm.FieldE (F192Unreduced)
open ProverX64V3Clmul.KeccakGkr.RowsSums (den half coef)
open ProverX64V3Clmul.Mle.EqEval (EAt)
open ProverAsm.Contract.Bus.Callees (X8At)
open ProverAsm.Bus.X64.Table.Prove.Bind (recOf bufOf upW den_sumUp)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- What the thread holds from here on: the linear part, `xb`, the state. -/
abbrev ownT (c : TCall) (r i : Nat) (v q : BitVec 64) (xb : List (BitVec 64 × Nat)) (P : Ptrs) (d : Driver) (pv : VecHdr) : List (BitVec 64 × Nat) :=
  P.blocks c.a.n ++ (someBlock q (256 * (tab d i).form.lin.length) ++ xb ++ [(v, 192 * newVecs c r i d)]) ++ pv.block 1

/-- **The state is built**, in the buffer `v`; the thread holds the linear part and `xb` besides. -/
structure Tail [Host] (c : TCall) (r i : Nat) (v q : BitVec 64) (xb : List (BitVec 64 × Nat)) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr)
    (m : MachineData) : Prop where
  act : Act c r i (someBlock q (256 * (tab d i).form.lin.length) ++ xb ++ [(v, 192 * newVecs c r i d)]) σ' lines P d sp bytes pv m
  lin : LinV c i q P d m
  vec : FW c m 432 (newVecs c r i d) ∧ FW c m 528 v.toNat
  align : v.toNat % 64 = 0
  state : ∀ j < newVecs c r i d, X8At m.dmem (off v (192 * j)) ((got c r i d).1 j)

/-- The ranges that a step may not write while `Tail` stands. -/
abbrev tailClear (L : List (Nat × Nat)) : Bool := turnClear L && clearAll L [1664, 1672] && clearAll L [224, 384, 392, 480, 488] && clearAll L [2480, 2488, 1120, 1312] && clearAll L [952, 960, 968, 1256] && clearAll L [432, 528]

/-- The frame's ranges that the sum of the groups writes. -/
def upL : List (Nat × Nat) := [(1632, 1664), (1376, 1408), (1088, 1120), (1024, 1056), (896, 928), (544, 576), (352, 384), (96, 128), (32, 64), (2112, 2144)]

/-- **The words `F` of the nine groups are the message of `expand`**: two words each of three coefficients of three sums. -/
def SumsOf (c : TCall) (r i : Nat) (d : Driver) (F : Nat → BitVec 64) : Prop := ∃ U : Nat → F192Unreduced,
  (∀ p < 3, ∀ k < 3, ∀ g : Bool, F (12 * p + 4 * k + g.toNat) ^^^ F (12 * p + 4 * k + 2 + g.toNat) = half g (coef (U p) k)) ∧
    (U 0).reduce.toE + (tab d i).form.constant = (got c r i d).2.1 ∧ (U 1).reduce.toE + (tab d i).form.constant = (got c r i d).2.2.1 ∧ (U 2).reduce.toE = (got c r i d).2.2.2

/-- The right sides' `Vec`s, at `g`: each has its buffer, with its length as the capacity. -/
def VecsAt (d : DataMem) (g : BitVec 64) (gs : List (Nat × Lin)) (rs : List (BitVec 64)) : Prop :=
  ∀ j < rs.length, WordAt d (off g (24 * j)) 8 (rightOf gs j).length ∧ WordAt d (off g (24 * j + 8)) 8 (rs.getD j 0).toNat

/-- The blocks of the right sides from number `t` on. -/
def rightsFrom (gs : List (Nat × Lin)) (rs : List (BitVec 64)) (t : Nat) : List (BitVec 64 × Nat) := (rs.zipIdx.drop t).flatMap fun x ↦ someBlock x.1 (256 * (rightOf gs x.2).length)

/-- **The slots are freed** (2663): the sums are in the frame, the right sides are still there. -/
structure Upped [Host] (c : TCall) (r i : Nat) (v q g : BitVec 64) (rs : List (BitVec 64)) (F : Nat → BitVec 64) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge) (bytes : List UInt8)
    (pv : VecHdr) (m : MachineData) : Prop where
  tail : Tail c r i v q (someBlock g (24 * rs.length) ++ rightsFrom (tab d i).form.groups rs 0) σ' lines P d sp bytes pv m
  sums : FrWords c F nine m
  value : SumsOf c r i d F
  vecs : VecsAt m.dmem g (tab d i).form.groups rs
  words : FW c m 448 rs.length ∧ FW c m 456 g.toNat ∧ FW c m 464 rs.length
  rbx : reg m .rbx = recOf P i

/-- **The first `t` right sides are freed** (2678, 2685); the constant is in the frame. -/
structure Drop [Host] (c : TCall) (r i : Nat) (v q g : BitVec 64) (rs : List (BitVec 64)) (F : Nat → BitVec 64) (t : Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge)
    (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop where
  tail : Tail c r i v q (someBlock g (24 * rs.length) ++ rightsFrom (tab d i).form.groups rs t) σ' lines P d sp bytes pv m
  sums : FrWords c F nine m
  value : SumsOf c r i d F
  vecs : VecsAt m.dmem g (tab d i).form.groups rs
  words : FW c m 448 rs.length
  const : FW c m 320 (F192.ofE (tab d i).form.constant).c0.toNat ∧ FW c m 328 (F192.ofE (tab d i).form.constant).c1.toNat ∧ FW c m 160 (F192.ofE (tab d i).form.constant).c2.toNat ∧ FW c m 168 (F192.ofE (tab d i).form.constant).c2.toNat
  r15 : reg m .r15 = g

/-- The registers of the loop over the right sides. -/
structure DropRegs (g : BitVec 64) (rs : List (BitVec 64)) (t : Nat) (m : MachineData) : Prop where
  lt : t < rs.length
  r13 : reg m .r13 = off g (24 * t + 8)
  rbx : reg m .rbx = BitVec.ofNat 64 (rs.length - t)

/-- **All but the linear part is freed** (2691). -/
structure Dropped [Host] (c : TCall) (r i : Nat) (v q : BitVec 64) (F : Nat → BitVec 64) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge)
    (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop where
  tail : Tail c r i v q [] σ' lines P d sp bytes pv m
  sums : FrWords c F nine m
  value : SumsOf c r i d F
  const : FW c m 320 (F192.ofE (tab d i).form.constant).c0.toNat ∧ FW c m 328 (F192.ofE (tab d i).form.constant).c1.toNat ∧ FW c m 160 (F192.ofE (tab d i).form.constant).c2.toNat ∧ FW c m 168 (F192.ofE (tab d i).form.constant).c2.toNat

end

section
variable {c : TCall} {m m' : MachineData} {L : List (Nat × Nat)} {bs : List (BitVec 64 × Nat)}

public theorem FrWords.stay {f : Nat → BitVec 64} {locs : List (Nat × Nat)} (h : FrWords c f locs m) (s : Stay c L bs m m') (hc : (locs.all fun p ↦ (List.range 4).all fun t ↦ clearAll L [p.2 + 8 * t]) = true) : FrWords c f locs m' :=
  fun p hp t ht ↦ s.word (List.all_eq_true.mp (List.all_eq_true.mp hc p hp) t (List.mem_range.mpr ht)) (.head _) (h p hp t ht)

public theorem VecsAt.keep {d d' : DataMem} {g : BitVec 64} {gs : List (Nat × Lin)} {rs : List (BitVec 64)} (h : VecsAt d g gs rs) (hg : Same d d' g (24 * rs.length)) : VecsAt d' g gs rs := fun j hj ↦
  ⟨word_same (h j hj).1 (hg.part _ _ (by omega)), word_same (h j hj).2 (hg.part _ _ (by omega))⟩

theorem rightsFrom_zero {gs : List (Nat × Lin)} {rs : List (BitVec 64)} : rightsFrom gs rs 0 = rightBlocks gs rs := rfl

theorem rightsFrom_succ {gs : List (Nat × Lin)} {rs : List (BitVec 64)} {t : Nat} (h : t < rs.length) : rightsFrom gs rs t = someBlock (rs.getD t 0) (256 * (rightOf gs t).length) ++ rightsFrom gs rs (t + 1) := by
  unfold rightsFrom
  rw [List.drop_eq_getElem_cons (by rw [List.length_zipIdx]; exact h), List.flatMap_cons, List.getElem_zipIdx, Nat.zero_add, ← List.getElem_eq_getD (h := h)]

theorem rightsFrom_end {gs : List (Nat × Lin)} {rs : List (BitVec 64)} : rightsFrom gs rs rs.length = [] := by
  unfold rightsFrom
  rw [List.drop_of_length_le (by rw [List.length_zipIdx])]
  rfl

end

section
variable [Host] {c : TCall} {k r i Sr t : Nat} {v q g s : BitVec 64} {rs : List (BitVec 64)} {F : Nat → BitVec 64} {xb xb' : List (BitVec 64 × Nat)} {σ' σ'' : RtState} {lines lines' : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver}
  {sp : Sponge} {bytes : List UInt8} {pv : VecHdr} {m m' : MachineData} {L : List (Nat × Nat)} {bs : List (BitVec 64 × Nat)}

omit [Host] in
/-- Blocks besides, at the front. -/
theorem ownT_split : (ownT c r i v q xb P d pv).Perm (xb ++ ownT c r i v q [] P d pv) := by
  refine List.perm_iff_count.mpr fun y ↦ ?_
  simp only [ownT, List.count_append, List.count_nil]
  omega

public theorem Tail.keptC (H : HomeC c) (h : Tail c r i v q xb σ' lines P d sp bytes pv m) : KeptC c (depth c.m0) σ' lines (ownT c r i v q xb P d pv) m := h.act.turn.keptC H

/-- **Across a step.** -/
public theorem Tail.stay (he : Entry c) (H : HomeC c) (h : Tail c r i v q xb σ' lines P d sp bytes pv m) (s : Stay c L bs m m') (hk : KeptC c (depth c.m0) σ'' lines' (ownT c r i v q xb' P d pv) m')
    (hb : ∀ b ∈ ownT c r i v q [] P d pv, b ∈ bs) (h14 : reg m' .r14 = reg m .r14) (h12 : reg m' .r12 = reg m .r12) (hc : tailClear L = true := by decide) : Tail c r i v q xb' σ'' lines' P d sp bytes pv m' := by
  simp only [tailClear, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩ := hc
  have hv : (v, 192 * newVecs c r i d) ∈ bs := hb _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (.head _))))
  exact ⟨h.act.stay he H s hk (fun b hx ↦ hb b ((List.mem_append.mp hx).elim (fun hx ↦ List.mem_append_left _ (List.mem_append_left _ hx)) (List.mem_append_right _))) h14 h12 (by simp only [c1, c2, c3, c4, Bool.and_self]),
    h.lin.stay s (fun b hx ↦ hb b (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hx))))) c5, ⟨s.word c6 (by decide) h.vec.1, s.word c6 (by decide) h.vec.2⟩, h.align,
    fun j hj ↦ x8_keep (h.state j hj) (Same.part (n := 192 * newVecs c r i d) (s.blocks.same hv le_rfl) _ _ (by omega))⟩

omit [Host] in
public theorem ownT_some {b : BitVec 64 × Nat} (hb : b ∈ xb) : b ∈ ownT c r i v q xb P d pv := ownT_split.mem_iff.mpr (List.mem_append_left _ hb)

omit [Host] in
public theorem ownT_nil {b : BitVec 64 × Nat} (hb : b ∈ ownT c r i v q [] P d pv) : b ∈ ownT c r i v q xb P d pv := ownT_split.mem_iff.mpr (List.mem_append_right _ hb)

/-- **A call of `free`**, of the first block besides. -/
public theorem Tail.drop (he : Entry c) (H : HomeC c) (hfree : FreeSpec c.rt Sr) (hSr : Sr + 3840 + 112 ≤ c.S) {b : BitVec 64 × Nat} {xb0 : List (BitVec 64 × Nat)} (h : Tail c r i v q xb0 σ' lines P d sp bytes pv m) (hx : xb0.Perm (b :: xb)) {s0 st : MachineState}
    (s1 : Stay c L (ownT c r i v q xb0 P d pv) m st.data) (k1 : KeptC c (depth c.m0 + 8) σ' lines (ownT c r i v q xb0 P d pv) st.data) (hpc : st.pc = Kraken.label! "free") (hdi : reg st.data .rdi = b.1)
    (h14 : reg st.data .r14 = reg m .r14) (h12 : reg st.data .r12 = reg m .r12) (hr : Reaches s0 st) (hc : tailClear L = true) {R : MachineState → Prop}
    (cont : ∀ st' σ2, Tail c r i v q xb σ2 lines P d sp bytes pv st'.data → Stay c L (ownT c r i v q xb P d pv) m st'.data → Stay c [] (ownT c r i v q xb P d pv) st.data st'.data → st'.pc = retOf st.data → Reaches s0 st' → (∀ x, calleeSaved x = true → reg st'.data x = reg st.data x) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hp : (ownT c r i v q xb0 P d pv).Perm (b :: ownT c r i v q xb P d pv) := ownT_split.trans ((List.Perm.append_right _ hx).trans (.cons _ ownT_split.symm))
  refine free_regs H hfree hSr k1 hp hpc hdi hr fun st2 σ2 k2 s2 p2 r2 sv ↦ ?_
  have s12 : Stay c L (ownT c r i v q xb P d pv) m st2.data := by
    have := s1.trans s2 fun x hx ↦ hp.mem_iff.mpr (.tail _ hx)
    rwa [List.append_nil] at this
  exact cont st2 σ2 (h.stay he H s12 k2 (fun _ ↦ ownT_nil) ((sv .r14 rfl).trans h14) ((sv .r12 rfl).trans h12) hc) s12 s2 p2 r2 sv

omit [Host] in
/-- **The groups' registers** in a template whose ghosts from 24 on are the groups' words. -/
theorem locR_ok [Kraken.Labels] {env : Env} {f : Nat → BitVec 64} (hf : ∀ n < 144, env.vars (24 + n) = f n) (h : AccAt c f m) :
    ∀ p ∈ (locR.map fun p ↦ (p.2, (List.range 4).map fun t ↦ Sym.var (24 + 4 * p.1 + t))), VecOk env p.2 (m.zmms.get512 p.1) := fun p hp ↦ by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
  have hv : ∀ p ∈ locR, ∀ t < 4, 4 * p.1 + t < 144 := by decide
  intro j hj
  have hj : 64 * j < 512 := hj
  rw [h.regs u hu j (by omega)]
  by_cases hj4 : j < 4
  · rw [ite_eq_left hj4]
    have e : vlaneAt ((List.range 4).map fun t ↦ Sym.var (24 + 4 * u.1 + t)) j = .var (24 + (4 * u.1 + j)) := by
      unfold vlaneAt
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj4, ← Nat.add_assoc]
      rfl
    rw [e]
    exact (hf _ (hv u hu j hj4)).symm
  · rw [ite_eq_right hj4]
    have e : vlaneAt ((List.range 4).map fun t ↦ Sym.var (24 + 4 * u.1 + t)) j = .lit 0 := by
      unfold vlaneAt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [List.length_map, List.length_range]; omega)]
      rfl
    rw [e]
    rfl

/-- **The sums of the groups, and `free`** (2595 to 2663). -/
theorem up_free (he : Entry c) (hp : Placed tableCode k) (hfree : FreeSpec c.rt Sr) (hSr : Sr + 3840 + 112 ≤ c.S) :
    Stretch k 2595 (fun m ↦ ∃ d0, SumAt c r i g q rs v s d0 c.T σ' lines P d sp bytes pv m) (At k 2663 fun m ↦ ∃ F σ'', Upped c r i v q g rs F σ'' lines P d sp bytes pv m) := by
  rintro m ⟨d0, h⟩
  have H : HomeC c := he.home (by omega)
  have hE := h.buf.ent
  have h0 := hE.act.turn
  have hk := h0.keptC H
  have hi := h0.lt
  let y := jobX c r i g q rs v s P d
  let f := sumW y d0 c.T
  obtain ⟨cs, hcs⟩ := h.done
  obtain ⟨n0, n1, -, -⟩ := Evals.Entry.inp_sizes he hi
  obtain ⟨hT0, hT⟩ := threads_few hk
  obtain ⟨-, f2, -, -, -⟩ := tab_facts he h0.words.lt.le h0.run hi
  have hb0 : 0 < 2 ^ varAt c.a r / 8 := h.buf.large
  have h8 : ¬ 2 ^ varAt c.a r < 8 := by omega
  have e8 : 2 ^ varAt c.a r = 8 * (2 ^ varAt c.a r / 8) := by
    have h3 : 3 ≤ varAt c.a r := by
      by_contra hc
      have : 2 ^ varAt c.a r < 2 ^ 3 := Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    obtain ⟨u, hu⟩ := Nat.pow_dvd_pow 2 h3
    omega
  have hV : newVecs c r i d = 2 * sideOf c r i d := by
    show max 1 (2 ^ (varAt c.a r + 1) / 8) * _ = 2 * (2 ^ varAt c.a r / 8 * _)
    rw [Nat.pow_succ, show max 1 (2 ^ varAt c.a r * 2 / 8) = 2 * (2 ^ varAt c.a r / 8) by omega, Nat.mul_assoc]
  have hgot : got c r i d = expandLarge y.s y.mcols y.eqr.toArray y.half := by
    have e : y.eqr.toArray = d.eqr := by show d.eqr.toList.toArray = d.eqr; simp
    rw [e, show y.mcols = (tab d i).cols from f2.symm]
    exact ite_eq_right h8
  -- The blocks, and the state.
  let xb0 : List (BitVec 64 × Nat) := (s, slotBytes * c.T) :: (someBlock g (24 * rs.length) ++ rightsFrom (tab d i).form.groups rs 0)
  have hp0 : (ownT c r i v q xb0 P d pv).Perm (ownE c i g q rs ((v, 384 * sideOf c r i d) :: (s, slotBytes * c.T) :: heldFrom y d0 c.T) P d pv) := by
    have e1 : heldFrom y d0 c.T = [] := heldFrom_end (y := y)
    have e2 : 192 * newVecs c r i d = 384 * sideOf c r i d := by rw [hV, ← Nat.mul_assoc]
    rw [e1]
    refine List.perm_iff_count.mpr fun z ↦ ?_
    simp only [ownT, ownE, xb0, entBlocks, e2, hE.len, rightsFrom_zero, List.count_append, List.count_cons, List.count_nil]
    omega
  have hsame : ∀ x, Made y x → m.dmem.get? x = d0.get? x := h.same
  have hvb : NoWrap v (384 * sideOf c r i d) := (own_live hk (ownE_more (.head _))).2.1
  have hvn : 192 * (2 * sideOf c r i d) ≤ 2 ^ 64 := by unfold NoWrap at hvb; omega
  have T0 : Tail c r i v q xb0 σ' lines P d sp bytes pv m :=
    { act := hE.act.stay he H (L := []) (stay_eq (bs := ownT c r i v q xb0 P d pv) rfl fun _ ↦ rfl) (hk.perm hp0) (fun b hb ↦ (List.mem_append.mp hb).elim (fun hb ↦ List.mem_append_left _ (List.mem_append_left _ hb)) (List.mem_append_right _)) rfl rfl
      lin := hE.lin
      vec := ⟨by rw [hV]; exact h.buf.words.nat 0 rfl (by omega), h.words.2.2⟩
      align := h.buf.align
      state := fun j hj ↦ by
        rw [hV] at hj
        rw [hgot]
        exact x8At_agree (state_all hcs (Nat.add_pos_left Nat.one_pos _) j hj) fun x hx ↦ hsame x (.inr (inRange_sub (o := 192 * j) (by show 192 * j + 192 ≤ 192 * (2 * sideOf c r i d); omega) hvn hx)) }
  have hmem : (s, slotBytes * c.T) ∈ ownT c r i v q xb0 P d pv := ownT_some (.head _)
  let vs : List (BitVec 64) := [gotAddr "free", s, BitVec.ofNat 64 c.T, 0, 0] ++ (List.range 144).map f
  have hrs : upT.regions (gh c vs) = frameReg c.m0 :: [(gotAddr "free", 8)] := rfl
  have far : ∀ n < 144, gh c vs (24 + n) = f n := fun n hn ↦ Bind.gh_far (hd := [_, _, _, _, _]) hn
  have hsm : "free" ∈ runtimeSyms := by decide +kernel
  refine table_walk (A := upT) (st := ⟨m, _⟩) H (T0.keptC H) h0.body.rbp hp wUp hrs ⟨got_seen H hk hsm, trivial⟩ ⟨trivial, trivial⟩ rfl rfl trivial (allOf_mk fun p hp ↦ ?_) ⟨rfl, trivial⟩ trivial (locR_ok far h.sums)
    (bs := sumB) rfl (by decide +kernel) ⟨trivial, rfl, trivial⟩ (Reaches.refl _)
    ⟨⟨8, upL, depth c.m0, by decide +kernel, by omega, fun st1 hl _ _ _ ↦ ?_⟩, ⟨0, upL, depth c.m0 + 8, by decide +kernel, by omega, fun st1 hl r1 k1 s1 ↦ ?_⟩, trivial⟩
  · rw [show upT.words = [fw 520 (.var 20), fw 1248 (.var 21), ⟨1, 0, 8, .label "free"⟩] ++ locM.flatMap fun p ↦ (List.range 4).map fun t ↦ fw (p.2 + 8 * t) (.var (24 + 4 * p.1 + t)) from rfl] at hp
    rcases List.mem_append.mp hp with hp | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact frame_in H hrs (.of h.words.2.1 rfl)
      · exact frame_in H hrs (.ofNat h.words.1)
      · show ByteWord _ (gotAddr "free" + BitVec.ofNat 64 0) 8 _
        rw [BitVec.add_zero]
        exact got_label hk hsm
    · obtain ⟨u, hu, hx⟩ := List.mem_flatMap.mp hp
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      have ht := List.mem_range.mp ht
      refine frame_in H hrs (.of (h.sums.mem u hu t ht) ?_)
      have e : gh c vs (24 + 4 * u.1 + t) = f (4 * u.1 + t) := (congrArg (gh c vs) (Nat.add_assoc 24 (4 * u.1) t)).trans (far _ ((by decide : ∀ p ∈ locM, ∀ t < 4, 4 * p.1 + t < 144) u hu t ht))
      exact congrArg BitVec.toNat e
  · have e : CmpOp.eq.apply .W64 (BitVec.ofNat 64 c.T) (BitVec.ofNat 64 0) = true := hl.2.1.1
    rw [eq64, decide_eq_true_eq] at e
    have := congrArg BitVec.toNat e
    rw [ofNat_word (by omega)] at this
    exact absurd this (by show ¬ c.T = 0; omega)
  have rg := fun {q : Reg64} {v} (hx : SState.reg _ q = some v) ↦ tmpl_reg hl hx
  have tab : ∀ p ∈ upE, p.1.eval (upT.envAt k (gh c vs) m) = den f p.2 := fun p hp ↦ by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    rw [den_names]
    exact far j (List.mem_range.mp hj)
  have hn : FrWords c (upW f) nine st1.data := fun p hp t ht ↦ by
    have := mem_leaf H hl.1 tab up_ok rfl p hp t ht
    beta_reduce at this
    rwa [den_sumUp] at this
  obtain ⟨U, u1, u2⟩ := message_sum hcs n0 n1
  refine T0.drop he H hfree hSr (List.Perm.refl _) s1 k1 hl.2.2.1 (rg (q := .rdi) (v := .var 20) (by decide +kernel)) (rg (q := .r14) (v := .reg .r14) (by decide +kernel)) (rg (q := .r12) (v := .reg .r12) (by decide +kernel)) r1 (by decide +kernel)
    fun st2 σ2 T2 s12 s2 p2 r2 sv ↦ .done _ (.inl ⟨p2.trans hl.2.2.2, upW f, σ2, ?_⟩)
  have w := fun {os : List Nat} {o v : Nat} (hc : clearAll upL os = true) (ho : o ∈ os) (hw : FW c m o v) ↦ s12.word hc ho hw
  exact
    { tail := T2
      sums := hn.stay s2 (by decide +kernel)
      value := ⟨U, u1, by rw [hgot]; exact congrArg (· + _) (u2 0 (by decide)), by rw [hgot]; exact congrArg (· + _) (u2 1 (by decide)), by rw [hgot]; exact u2 2 (by decide)⟩
      vecs := VecsAt.keep (fun j hj ↦ ⟨(hE.rights j hj).1, (hE.rights j hj).2.1⟩) (some_same fun b hb ↦ s12.blocks.same (ownT_some (List.mem_append_left _ hb)) le_rfl)
      words := ⟨w (os := [448]) (by decide +kernel) (by decide) (hE.len.symm ▸ hE.clo.rights.1), w (os := [456]) (by decide +kernel) (by decide) hE.clo.rights.2.1, w (os := [464]) (by decide +kernel) (by decide) (hE.len.symm ▸ hE.clo.rights.2.2)⟩
      rbx := (sv .rbx rfl).trans ((rg (q := .rbx) (v := .reg .rbx) (by decide +kernel)).trans h.rbx) }

/-- The constant of the table's form. -/
theorem Tail.constant (he : Entry c) (H : HomeC c) (h : Tail c r i v q xb σ' lines P d sp bytes pv m) : EAt m.dmem (off (recOf P i) 128) (tab d i).form.constant := by
  have h0 := h.act.turn
  have h6 := (he.sizes h0.words.lt.le h0.run).1
  have hT := h0.table.1
  rw [tabsAt_get (h6.symm ▸ h0.lt)] at hT
  have hwr := (h0.rec_seen H).1.noWrap
  unfold NoWrap at hwr
  simp only [tableBytes] at hwr
  have h1 : BytesAt m.dmem (off (off (recOf P i) 56) 72) (tab d i).form.constant.toBytes := hT.form.constant
  rw [off_off] at h1
  have h2 : (off (recOf P i) 128).toNat = (recOf P i).toNat + 128 := toNat_add_ofNat _ _ (by omega)
  have h3 : Statement.Bus.EsAt m.dmem (off (recOf P i) 128) [(tab d i).form.constant] := ⟨by show _ + 24 * 1 ≤ _; omega, by simpa using h1⟩
  have := ProverAsm.Bus.X64.Table.Prove.Send.es_at h3 (j := 0) rfl
  rwa [show off (off (recOf P i) 128) (24 * 0) = off (recOf P i) 128 from BitVec.add_zero _] at this

/-- **The constant is copied** (2663 to the loop over the right sides, or behind it). -/
theorem const_st (he : Entry c) (hp : Placed tableCode k) (hS : 3952 ≤ c.S) : Stretch k 2663 (Upped c r i v q g rs F σ' lines P d sp bytes pv) fun st ↦
    At k 2678 (fun m ↦ Drop c r i v q g rs F 0 σ' lines P d sp bytes pv m ∧ DropRegs g rs 0 m) st ∨ At k 2685 (Drop c r i v q g rs F rs.length σ' lines P d sp bytes pv) st := by
  intro m h
  have H : HomeC c := he.home hS
  have hk := h.tail.keptC H
  have hlen : rs.length < 2 ^ 64 := by rw [← h.words.1.2]; exact wordOf_lt_pow _ _ 8
  have as : ∀ a b : Nat, off (recOf P i) a + BitVec.ofNat 64 b = recOf P i + BitVec.ofNat 64 (a + b) := fun a b ↦ by rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  obtain ⟨k0, k1, k2⟩ := h.tail.constant he H
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, as] at k1
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, as] at k2
  let K := F192.ofE (tab d i).form.constant
  let vs : List (BitVec 64) := [recOf P i, K.c0, K.c1, K.c2, g, BitVec.ofNat 64 rs.length]
  have hrs : constT.regions (gh c vs) = frameReg c.m0 :: [(recOf P i, 224)] := rfl
  -- What both leaves have.
  have key : ∀ (lf : Leaf) (st1 : MachineState) (t : Nat), lf.Holds (constT.envAt k (gh c vs) m) k st1 → (t = 0 ∨ rs.length = 0) →
      (hasWord constT lf.S 0 328 (.var 20) && hasWord constT lf.S 0 336 (.var 21) && hasWord constT lf.S 0 168 (.var 22) && hasWord constT lf.S 0 176 (.var 22)) = true → lf.S.reg .r15 = some (.var 23) ∧ lf.S.reg .r14 = some (.reg .r14) ∧ lf.S.reg .r12 = some (.reg .r12) →
      KeptC c (depth c.m0) σ' lines (ownT c r i v q (someBlock g (24 * rs.length) ++ rightsFrom (tab d i).form.groups rs 0) P d pv) st1.data →
      Stay c [(160, 176), (320, 336)] (ownT c r i v q (someBlock g (24 * rs.length) ++ rightsFrom (tab d i).form.groups rs 0) P d pv) m st1.data → Drop c r i v q g rs F t σ' lines P d sp bytes pv st1.data := by
    intro lf st1 t hl ht hw ⟨a1, a2, a3⟩ k1 s1
    simp only [Bool.and_eq_true] at hw
    have e : rightsFrom (tab d i).form.groups rs t = rightsFrom (tab d i).form.groups rs 0 := by
      rcases ht with rfl | h0
      · rfl
      · rw [List.length_eq_zero_iff.mp h0]; unfold rightsFrom; simp
    have tw := fun {o v} (hx : hasWord constT lf.S 0 (o + 8) v = true) ↦ tmpl_word (k := k) (st := ⟨m, Host.addrOf (k + 2663)⟩) H hrs hl (o := o) (v := v) hx
    exact
      { tail := by rw [e]; exact h.tail.stay he H s1 k1 (fun _ ↦ ownT_nil) (hl.1.regs _ _ a2) (hl.1.regs _ _ a3)
        sums := h.sums.stay s1 (by decide +kernel)
        value := h.value
        vecs := h.vecs.keep (some_same fun b hb ↦ s1.blocks.same (ownT_some (List.mem_append_left _ hb)) le_rfl)
        words := s1.word (os := [448]) (by decide) (by decide) h.words.1
        const := ⟨tw (o := 320) hw.1.1.1, tw (o := 328) hw.1.1.2, tw (o := 160) hw.1.2, tw (o := 168) hw.2⟩
        r15 := hl.1.regs _ _ a1 }
  have hzero : ∀ b : Bool, CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 rs.length) (BitVec.ofNat 64 rs.length)) (BitVec.ofNat 64 0) = b → b = decide (rs.length = 0) := fun b hb ↦ by
    rw [← hb, zero64, decide_eq_decide]
    exact ⟨fun e ↦ by have := congrArg BitVec.toNat e; rwa [ofNat_word hlen] at this, fun e ↦ by rw [e]; rfl⟩
  refine table_walk (A := constT) (st := ⟨m, _⟩) H hk h.tail.act.turn.body.rbp hp wConst hrs ⟨(h.tail.act.turn.rec_seen H).1, trivial⟩ ⟨trivial, trivial⟩ rfl rfl ⟨h.rbx.trans (add_ofInt_zero _).symm, trivial⟩
    ⟨.of k0 rfl, .of k1 rfl, .of k2 rfl, frame_in H hrs (.of h.words.2.1 rfl), frame_in H hrs (.ofNat h.words.2.2), trivial⟩ trivial trivial (fun _ h ↦ by cases h) (bs := constB) rfl (by decide) ⟨trivial, trivial, trivial⟩ (Reaches.refl _)
    ⟨⟨8, [(160, 176), (320, 336)], depth c.m0, by decide +kernel, by omega, fun st1 hl _ k1 s1 ↦ .done _ (.inl (.inr ⟨hl.2.2, ?_⟩))⟩, ⟨8, [(160, 176), (320, 336)], depth c.m0, by decide +kernel, by omega, fun st1 hl _ k1 s1 ↦ .done _ (.inl (.inl ⟨hl.2.2, ?_, ?_⟩))⟩, trivial⟩
  · have h0 : rs.length = 0 := of_decide_eq_true (hzero _ hl.2.1.1).symm
    exact key _ st1 _ hl (.inr h0) (by decide +kernel) (by decide +kernel) k1 s1
  · exact key _ st1 0 hl (.inl rfl) (by decide +kernel) (by decide +kernel) k1 s1
  · have h0 : ¬ rs.length = 0 := of_decide_eq_false (hzero _ hl.2.1.1).symm
    exact ⟨by omega, tmpl_reg hl (r := .r13) (v := .bin .add .W64 (.var 23) (.lit 8)) (by decide +kernel) |>.trans (add64 _ _), tmpl_reg hl (r := .rbx) (v := .var 24) (by decide +kernel)⟩

/-- **One right side more is freed**: what a step leaves. -/
theorem Drop.next (h : Drop c r i v q g rs F t σ' lines P d sp bytes pv m) (hT : Tail c r i v q (someBlock g (24 * rs.length) ++ rightsFrom (tab d i).form.groups rs (t + 1)) σ'' lines P d sp bytes pv m')
    (s : Stay c [] (ownT c r i v q (someBlock g (24 * rs.length) ++ rightsFrom (tab d i).form.groups rs (t + 1)) P d pv) m m') (h15 : reg m' .r15 = reg m .r15) : Drop c r i v q g rs F (t + 1) σ'' lines P d sp bytes pv m' :=
  have w := fun {o v : Nat} (ho : clearAll [] [o] = true) (hw : FW c m o v) ↦ s.word ho (.head _) hw
  { tail := hT
    sums := h.sums.stay s (by decide +kernel)
    value := h.value
    vecs := h.vecs.keep (some_same fun b hb ↦ s.blocks.same (ownT_some (List.mem_append_left _ hb)) le_rfl)
    words := w (by decide) h.words
    const := ⟨w (by decide) h.const.1, w (by decide) h.const.2.1, w (by decide) h.const.2.2.1, w (by decide) h.const.2.2.2⟩
    r15 := h15.trans h.r15 }

/-- **A turn of the loop over the right sides.** -/
theorem drop_turn (he : Entry c) (hp : Placed tableCode k) (hfree : FreeSpec c.rt Sr) (hSr : Sr + 3840 + 112 ≤ c.S) : Stretch k 2678 (fun m ↦ Drop c r i v q g rs F t σ' lines P d sp bytes pv m ∧ DropRegs g rs t m) fun st ↦ ∃ σ'',
    At k 2678 (fun m ↦ Drop c r i v q g rs F (t + 1) σ'' lines P d sp bytes pv m ∧ DropRegs g rs (t + 1) m) st ∨ At k 2685 (Drop c r i v q g rs F rs.length σ'' lines P d sp bytes pv) st := by
  rintro m ⟨h, hg⟩
  have H : HomeC c := he.home (by omega)
  have hk := h.tail.keptC H
  have ht := hg.lt
  have hlen : rs.length < 2 ^ 64 := by rw [← h.words.2]; exact wordOf_lt_pow _ _ 8
  obtain ⟨v1, v2⟩ := h.vecs t ht
  have hln : (rightOf (tab d i).form.groups t).length < 2 ^ 64 := by rw [← v1.2]; exact wordOf_lt_pow _ _ 8
  have hsm : "free" ∈ runtimeSyms := by decide +kernel
  have esub : BinOp.sub.apply .W64 (BitVec.ofNat 64 (rs.length - t)) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (rs.length - (t + 1)) := by rw [sub64, subE (by omega)]; rfl
  have e24 : BinOp.add.apply .W64 (BitVec.ofNat 64 24) (off g (24 * t + 8)) = off g (24 * (t + 1) + 8) := by
    rw [add64, BitVec.add_comm, show 24 * (t + 1) + 8 = 24 * t + 8 + 24 by omega]
    exact off_off _ _ _
  -- The end of a turn.
  have fin : ∀ (st1 : MachineState) (σ2 : RtState) (b : Bool), Drop c r i v q g rs F (t + 1) σ2 lines P d sp bytes pv st1.data → reg st1.data .r13 = off g (24 * (t + 1) + 8) → reg st1.data .rbx = BitVec.ofNat 64 (rs.length - (t + 1)) →
      CmpOp.eq.apply .W64 (BinOp.sub.apply .W64 (BitVec.ofNat 64 (rs.length - t)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = b → st1.pc = Host.addrOf (k + if b then 2685 else 2678) →
        ∃ σ'', At k 2678 (fun m ↦ Drop c r i v q g rs F (t + 1) σ'' lines P d sp bytes pv m ∧ DropRegs g rs (t + 1) m) st1 ∨ At k 2685 (Drop c r i v q g rs F rs.length σ'' lines P d sp bytes pv) st1 := by
    intro st1 σ2 b h1 h2 h3 hb hpc
    have hb' : b = decide (t + 1 = rs.length) := by
      rw [← hb, esub, eq64, decide_eq_decide]
      exact ⟨fun e ↦ by have := congrArg BitVec.toNat e; rw [ofNat_word (by omega), ofNat_word (by omega)] at this; omega, fun e ↦ by rw [← e, Nat.sub_self]⟩
    by_cases hc : t + 1 = rs.length
    · rw [hb', decide_eq_true hc] at hpc
      exact ⟨σ2, .inr ⟨hpc, hc ▸ h1⟩⟩
    · rw [hb', decide_eq_false hc] at hpc
      exact ⟨σ2, .inl ⟨hpc, h1, by omega, h2, h3⟩⟩
  have hgb : (g, 24 * rs.length) ∈ ownT c r i v q (someBlock g (24 * rs.length) ++ rightsFrom (tab d i).form.groups rs t) P d pv := ownT_some (List.mem_append_left _ (by unfold someBlock; rw [ite_eq_right (by omega)]; exact .head _))
  have hsn : Seen c.S c.m0 m.dmem (off g (24 * t), 24) := (own_seen H hk hgb).part (by show 24 * t + 24 ≤ 24 * rs.length; omega) (by decide)
  let p := rs.getD t 0
  let n := (rightOf (tab d i).form.groups t).length
  let vs : List (BitVec 64) := [off g (24 * t), gotAddr "free", BitVec.ofNat 64 (rs.length - t), BitVec.ofNat 64 n, p]
  have hrs : dropT.regions (gh c vs) = frameReg c.m0 :: [(off g (24 * t), 24), (gotAddr "free", 8)] := rfl
  have e8 : off (off g (24 * t)) 8 = off g (24 * t + 8) := off_off _ _ _
  have hzero : ∀ b : Bool, CmpOp.eq.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 0) = b → b = decide (n = 0) := fun b hb ↦ by
    rw [← hb, eq64, decide_eq_decide]
    exact ⟨fun e ↦ by have := congrArg BitVec.toNat e; rwa [ofNat_word hln] at this, fun e ↦ by rw [e]⟩
  have e32 : off g (24 * t) + BitVec.ofInt 64 32 = off g (24 * (t + 1) + 8) := by
    rw [show BitVec.ofInt 64 32 = BitVec.ofNat 64 32 from rfl, show 24 * (t + 1) + 8 = 24 * t + 32 by omega]
    exact off_off _ _ _
  refine table_walk (A := dropT) (st := ⟨m, _⟩) H hk h.tail.act.turn.body.rbp hp wDrop hrs ⟨hsn, got_seen H hk hsm, trivial⟩ ⟨⟨.inl (by decide), trivial⟩, trivial, trivial⟩ rfl rfl
    ⟨hg.r13.trans e8.symm, hg.rbx, trivial⟩ ⟨?_, ?_, ?_, trivial⟩ ⟨rfl, trivial⟩ trivial (fun _ h ↦ by cases h) (bs := []) rfl rfl ⟨trivial, trivial, rfl, trivial⟩ (Reaches.refl _)
    ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl _ k1 s1 ↦ ?_⟩, ⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl _ k1 s1 ↦ ?_⟩, ⟨0, [], depth c.m0 + 8, by decide +kernel, by omega, fun st1 hl r1 k1 s1 ↦ ?_⟩, trivial⟩
  · show ByteWord m.dmem (off g (24 * t) + BitVec.ofNat 64 0) 8 _
    rw [BitVec.add_zero]
    exact .ofNat v1
  · show ByteWord m.dmem (off (off g (24 * t)) 8) 8 p
    rw [e8]
    exact .of v2 rfl
  · show ByteWord m.dmem (gotAddr "free" + BitVec.ofNat 64 0) 8 _
    rw [BitVec.add_zero]
    exact got_label hk hsm
  iterate 2
    have h0 : n = 0 := of_decide_eq_true (hzero _ hl.2.1.2.1).symm
    have e : rightsFrom (tab d i).form.groups rs t = rightsFrom (tab d i).form.groups rs (t + 1) := by
      rw [rightsFrom_succ ht, show (rightOf (tab d i).form.groups t).length = 0 from h0]
      rfl
    rw [e] at k1 s1
    have rg := fun {q : Reg64} {v} (hx : SState.reg _ q = some v) ↦ tmpl_reg hl hx
    have T1 := h.tail.stay he H s1 k1 (fun _ ↦ ownT_nil) (rg (q := .r14) (v := .reg .r14) (by decide +kernel)) (rg (q := .r12) (v := .reg .r12) (by decide +kernel))
    exact .done _ (.inl (fin st1 σ' _ (h.next T1 s1 (rg (q := .r15) (v := .reg .r15) (by decide +kernel))) ((rg (q := .r13) (v := .ptr 1 32) (by decide +kernel)).trans e32)
      ((rg (q := .rbx) (v := .bin .sub .W64 (.var 21) (.lit 1)) (by decide +kernel)).trans esub) hl.2.1.1 hl.2.2))
  have h0 : ¬ n = 0 := of_decide_eq_false (hzero _ hl.2.1.1).symm
  have rg := fun {q : Reg64} {v} (hx : SState.reg _ q = some v) ↦ tmpl_reg hl hx
  have hpm : (someBlock g (24 * rs.length) ++ rightsFrom (tab d i).form.groups rs t).Perm ((p, 256 * n) :: (someBlock g (24 * rs.length) ++ rightsFrom (tab d i).form.groups rs (t + 1))) := by
    rw [rightsFrom_succ ht, show someBlock (rs.getD t 0) (256 * (rightOf (tab d i).form.groups t).length) = [(p, 256 * n)] from ite_eq_right (by show ¬ 256 * n = 0; omega)]
    exact List.perm_middle
  refine h.tail.drop he H hfree hSr hpm s1 k1 hl.2.2.1 (rg (q := .rdi) (v := .var 23) (by decide +kernel)) (rg (q := .r14) (v := .reg .r14) (by decide +kernel)) (rg (q := .r12) (v := .reg .r12) (by decide +kernel)) r1 (by decide)
    fun st2 σ2 T2 s12 s2 p2 r2 sv ↦ ?_
  let vs2 : List (BitVec 64) := [off g (24 * t + 8), BitVec.ofNat 64 (rs.length - t)]
  have hrs2 : dropBackT.regions (gh c vs2) = frameReg c.m0 :: [] := rfl
  refine table_walk (A := dropBackT) (st := st2) H (T2.keptC H) T2.act.turn.body.rbp hp wDropBack hrs2 trivial trivial (p2.trans hl.2.2.2) rfl
    ⟨(sv .r13 rfl).trans ((rg (q := .r13) (v := .ptr 1 8) (by decide +kernel)).trans e8), (sv .rbx rfl).trans (rg (q := .rbx) (v := .var 21) (by decide +kernel)), trivial⟩ trivial trivial trivial (fun _ h ↦ by cases h) (bs := []) rfl rfl
    ⟨trivial, trivial, trivial⟩ r2 ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st3 hl3 _ k3 s3 ↦ ?_⟩, ⟨8, [], depth c.m0, by decide +kernel, by omega, fun st3 hl3 _ k3 s3 ↦ ?_⟩, trivial⟩
  all_goals
    have rg3 := fun {q : Reg64} {v} (hx : SState.reg _ q = some v) ↦ tmpl_reg hl3 hx
    have T3 := T2.stay he H s3 k3 (fun _ ↦ ownT_nil) (rg3 (q := .r14) (v := .reg .r14) (by decide +kernel)) (rg3 (q := .r12) (v := .reg .r12) (by decide +kernel))
    have h15 : reg st3.data .r15 = reg m .r15 := (rg3 (q := .r15) (v := .reg .r15) (by decide +kernel)).trans ((sv .r15 rfl).trans (rg (q := .r15) (v := .reg .r15) (by decide +kernel)))
    exact .done _ (.inl (fin st3 σ2 _ (h.next T3 (s12.trans s3 fun _ h ↦ h) h15) ((rg3 (q := .r13) (v := .bin .add .W64 (.lit 24) (.var 19)) (by decide +kernel)).trans e24)
      ((rg3 (q := .rbx) (v := .bin .sub .W64 (.var 20) (.lit 1)) (by decide +kernel)).trans esub) hl3.2.1.1 hl3.2.2))

/-- **The loop.** -/
theorem drop_loop (he : Entry c) (hp : Placed tableCode k) (hfree : FreeSpec c.rt Sr) (hSr : Sr + 3840 + 112 ≤ c.S) : ∀ (n t : Nat) (σ' : RtState), rs.length - t = n →
    Stretch k 2678 (fun m ↦ Drop c r i v q g rs F t σ' lines P d sp bytes pv m ∧ DropRegs g rs t m) fun st ↦ ∃ σ'', At k 2685 (Drop c r i v q g rs F rs.length σ'' lines P d sp bytes pv) st
  | 0, t, _, hn => fun _ h ↦ absurd h.2.lt (by omega)
  | n + 1, t, _, hn => stretch_bind (drop_turn he hp hfree hSr) fun _ ⟨σ2, h⟩ ↦ h.elim (fun h ↦ .inr ⟨2678, _, h, drop_loop he hp hfree hSr n (t + 1) σ2 (by omega)⟩) fun h ↦ .inl ⟨σ2, h⟩

/-- **The right sides' `Vec`s are freed.** -/
theorem drop_end (he : Entry c) (hp : Placed tableCode k) (hfree : FreeSpec c.rt Sr) (hSr : Sr + 3840 + 112 ≤ c.S) :
    Stretch k 2685 (Drop c r i v q g rs F rs.length σ' lines P d sp bytes pv) (At k 2691 fun m ↦ ∃ σ'', Dropped c r i v q F σ'' lines P d sp bytes pv m) := by
  intro m h
  have H : HomeC c := he.home (by omega)
  have hk := h.tail.keptC H
  have hlen : rs.length < 2 ^ 64 := by rw [← h.words.2]; exact wordOf_lt_pow _ _ 8
  have hsm : "free" ∈ runtimeSyms := by decide +kernel
  let vs : List (BitVec 64) := [gotAddr "free", g, BitVec.ofNat 64 rs.length]
  have hrs : dropEndT.regions (gh c vs) = frameReg c.m0 :: [(gotAddr "free", 8)] := rfl
  have hzero : ∀ b : Bool, CmpOp.eq.apply .W64 (BitVec.ofNat 64 rs.length) (BitVec.ofNat 64 0) = b → b = decide (rs.length = 0) := fun b hb ↦ by
    rw [← hb, eq64, decide_eq_decide]
    exact ⟨fun e ↦ by have := congrArg BitVec.toNat e; rwa [ofNat_word hlen] at this, fun e ↦ by rw [e]⟩
  have e0 : someBlock g (24 * rs.length) ++ rightsFrom (tab d i).form.groups rs rs.length = someBlock g (24 * rs.length) := by rw [rightsFrom_end, List.append_nil]
  have fin : ∀ (st1 : MachineState) (σ2 : RtState), Tail c r i v q [] σ2 lines P d sp bytes pv st1.data → Stay c [] (ownT c r i v q [] P d pv) m st1.data → Dropped c r i v q F σ2 lines P d sp bytes pv st1.data := fun st1 σ2 T s ↦
    have w := fun {o v : Nat} (ho : clearAll [] [o] = true) (hw : FW c m o v) ↦ s.word ho (.head _) hw
    ⟨T, h.sums.stay s (by decide +kernel), h.value, w (by decide) h.const.1, w (by decide) h.const.2.1, w (by decide) h.const.2.2.1, w (by decide) h.const.2.2.2⟩
  refine table_walk (A := dropEndT) (st := ⟨m, _⟩) H hk h.tail.act.turn.body.rbp hp wDropEnd hrs ⟨got_seen H hk hsm, trivial⟩ ⟨trivial, trivial⟩ rfl rfl ⟨h.r15, trivial⟩ ⟨frame_in H hrs (.ofNat h.words), ?_, trivial⟩ ⟨rfl, trivial⟩ trivial
    (fun _ h ↦ by cases h) (bs := []) rfl rfl ⟨trivial, rfl, trivial⟩ (Reaches.refl _)
    ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl _ k1 s1 ↦ ?_⟩, ⟨0, [], depth c.m0 + 8, by decide +kernel, by omega, fun st1 hl r1 k1 s1 ↦ ?_⟩, trivial⟩
  · show ByteWord m.dmem (gotAddr "free" + BitVec.ofNat 64 0) 8 _
    rw [BitVec.add_zero]
    exact got_label hk hsm
  all_goals have rg := fun {q : Reg64} {v} (hx : SState.reg _ q = some v) ↦ tmpl_reg hl hx
  · have h0 : rs.length = 0 := of_decide_eq_true (hzero _ hl.2.1.1).symm
    have e : someBlock g (24 * rs.length) ++ rightsFrom (tab d i).form.groups rs rs.length = [] := by rw [e0, h0]; rfl
    rw [e] at k1 s1
    exact .done _ (.inl ⟨hl.2.2, σ', fin st1 σ' (h.tail.stay he H s1 k1 (fun _ h ↦ h) (rg (q := .r14) (v := .reg .r14) (by decide +kernel)) (rg (q := .r12) (v := .reg .r12) (by decide +kernel))) s1⟩)
  · have h0 : ¬ rs.length = 0 := of_decide_eq_false (hzero _ hl.2.1.1).symm
    have hpm : (someBlock g (24 * rs.length) ++ rightsFrom (tab d i).form.groups rs rs.length).Perm [(g, 24 * rs.length)] := by
      rw [e0, show someBlock g (24 * rs.length) = [(g, 24 * rs.length)] from ite_eq_right (by omega)]
    exact h.tail.drop he H hfree hSr hpm s1 k1 hl.2.2.1 (rg (q := .rdi) (v := .var 20) (by decide +kernel)) (rg (q := .r14) (v := .reg .r14) (by decide +kernel)) (rg (q := .r12) (v := .reg .r12) (by decide +kernel)) r1 (by decide)
      fun st2 σ2 T2 s12 _ p2 _ _ ↦ .done _ (.inl ⟨p2.trans hl.2.2.2, σ2, fin st2 σ2 T2 s12⟩)

/-- **From the slots' sum to the reductions** (2595 to 2691): the slots, the right sides and their `Vec`s are freed. -/
public theorem drop_all (he : Entry c) (hp : Placed tableCode k) (hfree : FreeSpec c.rt Sr) (hSr : Sr + 3840 + 112 ≤ c.S) :
    Stretch k 2595 (fun m ↦ ∃ d0, SumAt c r i g q rs v s d0 c.T σ' lines P d sp bytes pv m) (At k 2691 fun m ↦ ∃ F σ'', Dropped c r i v q F σ'' lines P d sp bytes pv m) := by
  have last : ∀ F σ2, Stretch k 2685 (Drop c r i v q g rs F rs.length σ2 lines P d sp bytes pv) (At k 2691 fun m ↦ ∃ F σ'', Dropped c r i v q F σ'' lines P d sp bytes pv m) := fun F σ2 ↦
    stretch_bind (drop_end he hp hfree hSr) fun _ ⟨hpc, σ3, h⟩ ↦ .inl ⟨hpc, F, σ3, h⟩
  exact stretch_bind (up_free he hp hfree hSr) fun _ ⟨hpc, F, σ2, h⟩ ↦ .inr ⟨2663, _, ⟨hpc, h⟩, stretch_bind (const_st he hp (by omega)) fun _ h ↦ h.elim
    (fun h ↦ .inr ⟨2678, _, h, stretch_bind (drop_loop he hp hfree hSr _ 0 σ2 rfl) fun _ ⟨σ3, h⟩ ↦ .inr ⟨2685, _, h, last F σ3⟩⟩) fun h ↦ .inr ⟨2685, _, h, last F σ2⟩⟩

end

#guard_axioms drop_all

end ProverAsm.Bus.X64.Table.Prove.Msg
