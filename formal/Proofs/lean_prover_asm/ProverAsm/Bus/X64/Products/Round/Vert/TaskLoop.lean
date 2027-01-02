module

public import ProverAsm.Bus.X64.Products.Round.Vert.TaskRun
import ProverAsm.Bus.X64.Products.Kit.Cmp
import ProverAsm.Bus.X64.Products.Two.LoopFacts
import ProverAsm.Bus.X64.Products.Round.WeightsFacts
import ProverAsm.Heavy

/-!
# The vertical fold: the list of the tasks

`tasks_run`: from 7429 to 7613: the list of the fold's tasks (`vfoldTasks`) is in a block of the heap, its `Vec` at 648.
-/

namespace ProverAsm.Bus.X64.Products.Vert

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame ProverAsm.Bus.X64.Products.Build

set_option Elab.async false

@[expose] public section

/-- **The tasks' `Vec`** at 648, in the buffer `p` of `c` places. -/
structure TaskVec (m0 : MachineData) (n : Nat → Nat) (p : BitVec 64) (c : Nat) (m : MachineData) : Prop where
  cap : FW m0 m 648 c
  ptr : FW m0 m 656 p.toNat
  len : FW m0 m 664 (vfoldTasks n).length
  le : (vfoldTasks n).length ≤ c
  al : p.toNat % 8 = 0
  list : Listed n m.dmem p (vfoldTasks n).length

end

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 m1 : MachineData} {k : Nat} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat}
  {Q : MachineState → Prop} {own hold : List (BitVec 64 × Nat)} {d0 : DataMem} {n : Nat → Nat} {p : BitVec 64} {c j l f t : Nat} {op : BitVec 64} {ln : Nat}

local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0
local notation "Tk'" => Tk rt S σ T pool wp tb cell sc g m0 own hold d0 lines n m1

/-- **The words that the loop reads and does not write.** -/
@[expose] def NumWords (m0 m : MachineData) (n : Nat → Nat) (op : BitVec 64) (ln : Nat) : Prop := (∀ u < 3, FW m0 m (1416 + 8 * u) (n u)) ∧ FW m0 m 1240 op.toNat ∧ FW m0 m 1248 ln

omit [Host] in
theorem cnt_pos {u : Nat} (hn : ∀ u < 3, 0 < n u ∧ n u < 2 ^ 52) (hu : u < 3) : 0 < cnt n u ∧ cnt n u < 2 ^ 48 := by
  have := hn u hu
  unfold cnt
  omega

/-- What the end of the loop gives. -/
@[expose] def TaskEnd (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (g : ProductsArgs) (m0 m1 : MachineData) (k : Nat) (s0 : MachineState) (lines : Nat → BitVec 64 × Nat)
    (Q : MachineState → Prop) (own hold : List (BitVec 64 × Nat)) (d0 : DataMem) (n : Nat → Nat) (op : BitVec 64) (ln : Nat) : Prop :=
  ∀ st' σ'' p c, st'.pc = Host.addrOf (k + 7613) → Hold rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0 wrV hold d0 lines (depth m0) ((p, 16 * c) :: own) σ'' st'.data → TaskVec m0 n p c st'.data →
    FW m0 st'.data 160 op.toNat → FW m0 st'.data 224 ln → FrSame m0 wrK m1.dmem st'.data.dmem → Reaches s0 st' → Eventually (step1 Host.exe) Q st'

/-- The ghosts of the head of the loop. -/
@[expose] def turnG (p : BitVec 64) (c j l f : Nat) (n : Nat → Nat) (op : BitVec 64) (ln : Nat) : List (BitVec 64) :=
  tkG p c j l f [BitVec.ofNat 64 (n 0), BitVec.ofNat 64 (n 1), BitVec.ofNat 64 (n 2), op, BitVec.ofNat 64 ln]

omit [Host] in
theorem turnG_n : ∀ {u : Nat}, u + 1 < 3 → ghosts m0 (turnG p c j l f n op ln) (27 + u) = BitVec.ofNat 64 (n (u + 1))
  | 0, _ | 1, _ => rfl

set_option maxHeartbeats 2000000 in
/-- **The head of the loop** (7526) after the task `i` of the tree `t`: the next task is known, or there is none. -/
theorem turn_step (H : Home') (hp : Placed productsCode k) (hn : ∀ u < 3, 0 < n u ∧ n u < 2 ^ 52) (hln : ln < 2 ^ 64) (W : NumWords m0 m1 n op ln) {i : Nat} (ht : t < 3) (hi : i < cnt n t) (hj : j = pre n t + i + 1)
    (h : Tk' p c j (cnt n t - (i + 1)) (32 * (i + 1)) t σ' st.data) (hpc : st.pc = Host.addrOf (k + 7526)) (hs : Reaches s0 st) (fin : TaskEnd rt S σ T pool wp tb cell sc g m0 m1 k s0 lines Q own hold d0 n op ln)
    (cont : ∀ st' t' i', t' < 3 → i' < cnt n t' → j = pre n t' + i' → st'.pc = Host.addrOf (k + 7559) → Tk' p c j (cnt n t' - i') (32 * i') t' σ' st'.data → Reaches s0 st' → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  obtain ⟨c61, hw, -⟩ := h.small
  obtain ⟨n1, n2⟩ := cnt_pos hn ht
  have hle := h.le
  have R := h.regs
  generalize hl : cnt n t - (i + 1) = l at h R
  generalize hf : 32 * (i + 1) = f at h R
  have hm : (p, 16 * c) ∈ (p, 16 * c) :: own := List.mem_cons_self
  let vs := turnG p c j l f n op ln
  have hrs : (turn t).regions (ghosts m0 vs) = frameReg m0 :: [] := rfl
  have nat : ∀ {v : Nat}, v < 2 ^ 64 → (BitVec.ofNat 64 v).toNat = v := fun h ↦ by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  have nw : ∀ u < 3, FW m0 st.data (1416 + 8 * u) (BitVec.ofNat 64 (n u)).toNat := fun u hu ↦ by
    rw [nat (by have := (hn u hu).2; omega)]
    exact h.frame.word ((by decide : ∀ u < 3, clear wrK (1416 + 8 * u) = true) u hu) (by omega) (W.1 u hu)
  have zl : ∀ {b : Bool}, (SBool.not (zero (.var 24))).eval ((turn t).envAt k (ghosts m0 vs) st.data) = b → b = decide (l ≠ 0) := fun {b} hb ↦ by
    have h1 : (zero (.var 24)).eval ((turn t).envAt k (ghosts m0 vs) st.data) = decide (l = 0) := zero_nat (n := l) rfl (by omega)
    have h2 : (!(zero (.var 24)).eval ((turn t).envAt k (ghosts m0 vs) st.data)) = b := hb
    rw [← h2, h1, decide_not]
  have mv : ∀ {st1 : MachineState}, (∀ q, ¬ scratchRet m0 S q → (∀ p ∈ ([] : List (Nat × Nat × Nat)), ∀ b n', ((turn t).regions (ghosts m0 vs))[p.1]? = some (b, n') → ¬ (b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2)) → st1.data.dmem.get? q = st.data.dmem.get? q) →
      Listed n st1.data.dmem p j := fun {st1} o1 i hi x hxi ↦ by
    obtain ⟨z1, z2⟩ := h.list i hi x hxi
    have mv : ∀ {o v : Nat}, o + 8 ≤ 16 * c → UsizeAt st.data.dmem (off p o) v → UsizeAt st1.data.dmem (off p o) v := fun ho hu ↦ ProverAsm.Bus.X64.UsizeAt.of_eq hu fun i hi ↦ by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact o1 _ (h.hold.kept.own_stk H hm (inRange_lt' (by simp only; omega))) fun _ h ↦ by cases h
    exact ⟨mv (by omega) z1, mv (by omega) z2⟩
  have more : ∀ st1, Got rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 σ' lines ((p, 16 * c) :: own) (turn t) (ghosts m0 vs) k st.data
      { stop := some (.at 7559), conds := [(.not (zero (.var 24)), true)], regs := restR ++ [(.rbx, .var 24), (.rdx, .var 25), (.r13, .lit t), (.r12, .lit (t + 1))] } st1 →
      Hold rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0 wrV hold d0 lines (depth m0) ((p, 16 * c) :: own) σ' st1.data → Reaches s0 st1 → Eventually (step1 Host.exe) Q st1 := fun st1 G P1 s1 ↦ by
    obtain ⟨-, f1, o1, r1, -⟩ := G.live rfl
    replace f1 : FrSame m0 [] st.data.dmem st1.data.dmem := f1
    obtain ⟨-, a1, a2, a3, a4, a5, a6, a7, a8, a9, -⟩ := r1
    have h0 : l ≠ 0 := of_decide_eq_true (zl G.conds.1).symm
    exact cont st1 t (i + 1) ht (by omega) (by omega) (G.stop _ rfl) (by rw [hl, hf]; exact ⟨P1, ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, h.al, h.le, h.four, mv o1, f1.word rfl (by decide) h.w160, f1.word rfl (by decide) h.w224, h.frame.into f1 (by decide)⟩) s1
  have rg := (⟨R.r13, R.r12, R.rax, R.rdi, R.r14, R.r8, R.r9, R.rbx, R.rdx, trivial⟩ : AllOf (fun q : Reg64 × Sym ↦ reg st.data q.1 = q.2.eval ((turn t).envAt k (ghosts m0 vs) st.data)) ((.r13, .lit t) :: (.r12, .lit (t + 1)) :: listR))
  have wd : AllOf (fun x : Nat × Sym ↦ WordAt st.data.dmem (gf m0 x.1) 8 (x.2.eval ((turn t).envAt k (ghosts m0 vs) st.data)).toNat) [(1416, .var 26), (1424, .var 27), (1432, .var 28), (1240, .var 29), (1248, .var 30)] :=
    ⟨nw 0 (by decide), nw 1 (by decide), nw 2 (by decide), h.frame.word rfl (by decide) W.2.1, by show FW m0 st.data 1248 (BitVec.ofNat 64 ln).toNat; rw [nat hln]; exact h.frame.word rfl (by decide) W.2.2, trivial⟩
  by_cases h2 : t = 2
  · -- The last tree.
    have hok := turn_ok t ht
    have hwt : wTurn t = { stop := some (.at 7559), conds := [(.not (zero (.var 24)), true)], regs := restR ++ [(.rbx, .var 24), (.rdx, .var 25), (.r13, .lit t), (.r12, .lit (t + 1))] } ::
        [{ stop := some (.at 7613), conds := [(.not (zero (.var 24)), false)], regs := [(.rbp, .reg .rbp)], wr := [(160, 168), (224, 232), (648, 672)], words := [(648, .var 21), (656, .var 20), (664, .var 22), (160, .var 29), (224, .var 30)] }] := by
      unfold wTurn; rw [ite_eq_left h2]
    rw [hwt] at hok
    refine h.hold.walk H hp hok (bs := []) (bd := []) (fs := [(1416, .var 26), (1424, .var 27), (1432, .var 28), (1240, .var 29), (1248, .var 30)]) (ms := []) ⟨rfl, rfl, rfl, rfl⟩ hrs (fun _ h ↦ by cases h) .nil hpc rg wd (fun _ h ↦ by cases h)
      trivial trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (c := (0, 0)) (.inl rfl) (fun w hw q hq ↦ ?_) hs ⟨fun st1 G s1 hlv ↦ more st1 G (hlv rfl).1 s1, fun st1 G s1 hlv ↦ ?_, trivial⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> cases hq
    obtain ⟨P1, -⟩ := hlv rfl
    obtain ⟨-, f1, o1, -, w1, -⟩ := G.live rfl
    obtain ⟨x1, x2, x3, x4, x5, -⟩ := w1
    have h0 : l = 0 := by simpa using of_decide_eq_false (zl G.conds.1).symm
    have hlen : j = (vfoldTasks n).length := by
      subst h2
      have : pre n 3 = pre n 2 + cnt n 2 := rfl
      rw [tasks_len]
      omega
    refine fin st1 σ' p c (G.stop _ rfl) P1 ⟨?_, x2, ?_, by rw [← hlen]; exact hle, h.al, by rw [← hlen]; exact mv o1⟩ x4 ?_ (h.frame.into f1 (by decide)) s1
    · rw [← nat (v := c) (by omega)]; exact x1
    · rw [← hlen, ← nat (v := j) (by omega)]; exact x3
    · rw [← nat hln]; exact x5
  have h3 : t + 1 < 3 := by omega
  have hok := turn_ok t ht
  have hwt : wTurn t = [{ stop := some (.at 7559), conds := [(.not (zero (.var 24)), true)], regs := restR ++ [(.rbx, .var 24), (.rdx, .var 25), (.r13, .lit t), (.r12, .lit (t + 1))] }, { dead := true, conds := [(zero (.var (27 + t)), true)] },
      { stop := some (.at 7559), conds := [(.not (zero (.var 24)), false)], regs := restR ++ [(.rbx, nextS t), (.rdx, .lit 0), (.r13, .lit (t + 1)), (.r12, .lit (t + 2))] }] := by
    unfold wTurn; rw [ite_eq_right h2]
  rw [hwt] at hok
  have vn : ∀ {m : MachineData}, (Sym.var (27 + t)).eval ((turn t).envAt k (ghosts m0 vs) m) = BitVec.ofNat 64 (n (t + 1)) := fun {m} ↦ by
    exact turnG_n h3
  obtain ⟨b1, b2⟩ := hn (t + 1) h3
  refine h.hold.walk H hp hok (bs := []) (bd := []) (fs := [(1416, .var 26), (1424, .var 27), (1432, .var 28), (1240, .var 29), (1248, .var 30)]) (ms := []) ⟨rfl, rfl, rfl, rfl⟩ hrs (fun _ h ↦ by cases h) .nil hpc rg wd (fun _ h ↦ by cases h)
    trivial trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (c := (0, 0)) (.inl rfl) (fun w hw q hq ↦ ?_) hs ⟨fun st1 G s1 hlv ↦ more st1 G (hlv rfl).1 s1, fun st1 G _ _ ↦ ?_, fun st1 G s1 hlv ↦ ?_, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> cases hq
  · exfalso
    have hc : (zero (.var (27 + t))).eval ((turn t).envAt k (ghosts m0 vs) st.data) = true := G.conds.1
    rw [zero_nat vn (by omega), decide_eq_false (by omega)] at hc
    exact absurd hc (by decide)
  obtain ⟨P1, -⟩ := hlv rfl
  obtain ⟨-, f1, o1, r1, -⟩ := G.live rfl
  replace f1 : FrSame m0 [] st.data.dmem st1.data.dmem := f1
  obtain ⟨-, a1, a2, a3, a4, a5, a6, a7, a8, a9, -⟩ := r1
  have h0 : l = 0 := by simpa using of_decide_eq_false (zl G.conds.1).symm
  exact cont st1 (t + 1) 0 h3 (cnt_pos hn h3).1 (by rw [pre]; omega) (G.stop _ rfl) ⟨P1, ⟨a1, a2, a3, a4, a5, a6.trans (tasksUp_eval vn (trunc_eval vn) (by omega) (by omega)), a7, a8, a9⟩, h.al, h.le, h.four, mv o1, f1.word rfl (by decide) h.w160,
    f1.word rfl (by decide) h.w224, h.frame.into f1 (by decide)⟩ s1

/-- **The loop**, by the number of the tasks that are left. -/
theorem tasks_loop (H : Home') (hp : Placed productsCode k) (hre : RustReallocSpec rt Sr) (hSr : Sr + 3184 ≤ S) (hh : ∀ b ∈ hold, b ∈ own) (hn : ∀ u < 3, 0 < n u ∧ n u < 2 ^ 52) (hln : ln < 2 ^ 64) (W : NumWords m0 m1 n op ln)
    (stop : ∀ st', ProductsRefused k s0 st' → Q st') (fin : TaskEnd rt S σ T pool wp tb cell sc g m0 m1 k s0 lines Q own hold d0 n op ln) :
    ∀ (r : Nat) {st : MachineState} {σ' : RtState} {p : BitVec 64} {c j t i : Nat}, pre n 3 - j = r → t < 3 → i < cnt n t → j = pre n t + i + 1 → Tk' p c j (cnt n t - (i + 1)) (32 * (i + 1)) t σ' st.data → st.pc = Host.addrOf (k + 7526) → Reaches s0 st →
      Eventually (step1 Host.exe) Q st := by
  intro r
  induction r with
  | zero =>
    intro st σ' p c j t i hr ht hi hj h hpc hs
    refine turn_step H hp hn hln W ht hi hj h hpc hs fin fun st1 t' i' ht' hi' hj' _ _ _ ↦ absurd (pre_le n ht' hi') (by omega)
  | succ r ih =>
    intro st σ' p c j t i hr ht hi hj h hpc hs
    refine turn_step H hp hn hln W ht hi hj h hpc hs fin fun st1 t' i' ht' hi' hj' pc1 h1 s1 ↦ ?_
    have hc := cnt_pos hn ht'
    refine push_step H hp hre hSr hh h1 pc1 ht' (by omega) (by omega) (by omega) (by rw [hj']; exact tasks_get n ht' hi') s1 stop fun st2 σ2 p2 c2 pc2 h2 s2 ↦ ?_
    exact ih (j := j + 1) (by omega) ht' hi' (by omega) (by rw [show cnt n t' - (i' + 1) = cnt n t' - i' - 1 by omega, show 32 * (i' + 1) = 32 * i' + 32 by omega]; exact h2) pc2 s2

set_option maxHeartbeats 2000000 in
/-- **The list of the tasks** (7429 to 7613). -/
theorem tasks_run (H : Home') (hp : Placed productsCode k) (hra : RustAllocSpec rt Sr) (hre : RustReallocSpec rt Sr) (hSr : Sr + 3184 ≤ S) (hh : ∀ b ∈ hold, b ∈ own) (hn : ∀ u < 3, 0 < n u ∧ n u < 2 ^ 52) (hln : ln < 2 ^ 64) {dst : Nat → BitVec 64}
    (P : Hold rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0 wrV hold d0 lines (depth m0) own σ' st.data) (hpc : st.pc = Host.addrOf (k + 7429)) (N : Nums st.data n dst 3) (W : NumWords m0 st.data n op ln) (hs : Reaches s0 st)
    (stop : ∀ st', ProductsRefused k s0 st' → Q st')
    (fin : ∀ st' σ'' p c, st'.pc = Host.addrOf (k + 7613) → Hold rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0 wrV hold d0 lines (depth m0) ((p, 16 * c) :: own) σ'' st'.data → TaskVec m0 n p c st'.data →
      FW m0 st'.data 160 op.toNat → FW m0 st'.data 224 ln → (∀ u < 3, FW m0 st'.data (2312 + 8 * u) (dst u).toNat) → FrSame m0 wrC st.data.dmem st'.data.dmem → Reaches s0 st' → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  obtain ⟨n1, n2⟩ := hn 0 (by decide)
  obtain ⟨c1, c2⟩ := cnt_pos hn (u := 0) (by decide)
  let vs : List (BitVec 64) := [0, 0, BitVec.ofNat 64 (n 0), BitVec.ofNat 64 (n 1), BitVec.ofNat 64 (n 2), dst 0, dst 1, dst 2]
  have hrs : first.regions (ghosts m0 vs) = frameReg m0 :: [] := rfl
  have e0 : (less1 (tasksUp (.var 20) (.var 20))).eval (first.envAt k (ghosts m0 vs) st.data) = BitVec.ofNat 64 (cnt n 0 - 1) := less1_eval (tasksUp_eval (n := n 0) (n' := n 0) rfl rfl rfl (by omega)) c1
  have e1 : cntS.eval (first.envAt k (ghosts m0 vs) st.data) = BitVec.ofNat 64 (cnt n 0) := (plus1_eval e0 (by omega)).trans (by rw [Nat.sub_add_cancel c1])
  have e2 : capS.eval (first.envAt k (ghosts m0 vs) st.data) = BitVec.ofNat 64 (max (cnt n 0) 4) := by
    have e : capS.eval (first.envAt k (ghosts m0 vs) st.data) = if (!CmpOp.ult.apply .W64 (cntS.eval (first.envAt k (ghosts m0 vs) st.data)) (BitVec.ofNat 64 5)) then cntS.eval (first.envAt k (ghosts m0 vs) st.data) else BitVec.ofNat 64 4 := rfl
    rw [e, e1, cmp_ult (by omega) (by decide) rfl]
    by_cases h : cnt n 0 < 5
    · rw [decide_eq_true h, ite_eq_right (by decide), Nat.max_eq_right (by omega)]
    · rw [decide_eq_false h, ite_eq_left (by decide), Nat.max_eq_left (by omega)]
  generalize hC : max (cnt n 0) 4 = C at e2
  have nat : ∀ {v : Nat}, v < 2 ^ 64 → (BitVec.ofNat 64 v).toNat = v := fun h ↦ by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  refine P.walk H hp first_ok (bs := []) (bd := []) (fs := []) (ms := []) ⟨rfl, rfl, rfl, rfl⟩ hrs (fun _ h ↦ by cases h) .nil hpc ⟨N.r14, N.r13, N.rbx, N.dst 0 (by decide), N.dst 1 (by decide), N.dst 2 (by decide), N.rsi, trivial⟩ trivial (fun _ h ↦ by cases h)
    trivial trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (c := (0, 0)) (.inl rfl) (fun w hw q hq ↦ ?_) hs ⟨fun st1 G _ _ ↦ ?_, fun st1 G s1 hlv ↦ ?_, trivial⟩
  · simp only [wFirst, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> cases hq
  · exfalso
    have hc : (zero (.var 20)).eval (first.envAt k (ghosts m0 vs) st.data) = true := G.conds.1
    rw [zero_nat (n := n 0) rfl (by omega), decide_eq_false (by omega)] at hc
    exact absurd hc (by decide)
  obtain ⟨P1, -⟩ := hlv rfl
  obtain ⟨-, f1, -, r1, w1, -⟩ := G.live rfl
  obtain ⟨-, a1, a2, a3, a4, a5, a6, a7, a8, -⟩ := r1
  obtain ⟨x1, x2, x3, x4, -⟩ := w1
  let vs1 : List (BitVec 64) := [0, 0, 0, BitVec.ofNat 64 C, BitVec.ofNat 64 (cnt n 0 - 1), BitVec.ofNat 64 (16 * C), BitVec.ofNat 64 (cnt n 0)]
  have hrs1 : firstRoom.regions (ghosts m0 vs1) = frameReg m0 :: [] := rfl
  refine P1.walk H hp firstRoom_ok (bs := []) (bd := []) (fs := []) (ms := []) ⟨rfl, rfl, rfl, rfl⟩ hrs1 (fun _ h ↦ by cases h) .nil (G.stop _ rfl) ⟨a1, a2.trans e1, a3.trans e2, a4.trans (shl4_eval e2), a5, a6.trans e0, a7, a8, trivial⟩ trivial (fun _ h ↦ by cases h)
    trivial trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (c := (0, 0)) (.inl rfl) (fun w hw q hq ↦ ?_) s1 ⟨fun st2 G2 _ _ ↦ ?_, fun st2 G2 s2 hlv2 ↦ ?_, trivial⟩
  · simp only [wFirstRoom, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> cases hq
  · exfalso
    have hc : firstC.eval (firstRoom.envAt k (ghosts m0 vs1) st1.data) = true := G2.conds.1
    have : firstC.eval (firstRoom.envAt k (ghosts m0 vs1) st1.data) = false := either_no ((above_eval (x := 16 * C) (y := 9223372036854775800) rfl rfl (by omega) (by decide)).trans (decide_eq_false (by omega)))
      ((above_eval (x := cnt n 0) (y := 1152921504606846975) rfl rfl (by omega) (by decide)).trans (decide_eq_false (by omega)))
    rw [this] at hc
    exact absurd hc (by decide)
  obtain ⟨P2, -⟩ := hlv2 rfl
  obtain ⟨-, f2, -, r2, w2, -⟩ := G2.live rfl
  obtain ⟨-, b1, b2, b3, b4, b5, b6, -⟩ := r2
  obtain ⟨y1, y2, -⟩ := w2
  obtain ⟨g1, g2⟩ := G2.stop _ rfl
  refine P2.rust_alloc H hra hSr (n := 16 * C) g1 (by rw [b1]; exact nat (by omega)) (by rw [b2]; rfl) (by omega) s2 fun st3 σ3 own' hcase P3 A ↦ ?_
  have f3 : FrSame m0 wrC st.data.dmem st3.data.dmem := ((f1.mono (by decide)).into f2 (by decide)).into A.frame (by decide)
  have kw : ∀ {o v : Nat}, o + 8 ≤ 3072 → FW m0 st2.data o v → FW m0 st3.data o v := fun ho h ↦ A.frame.word rfl ho h
  rcases hcase with ⟨hx0, rfl, href⟩ | ⟨hx0, hx8, rfl⟩
  · refine err_run H hp firstNil_ok (xs := [(.rax, .lit 0)]) (fs := [(128, .lit 8)]) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl P3 (A.pc.trans g2) ⟨hx0, trivial⟩ ⟨kw (by decide) y1, trivial⟩ (Reaches.refl st3) fun st' s' he ↦ stop st' ?_
    have := A.answered (· = 0) hx0 st' s'
    rw [g2] at this
    exact lib_stop (i := 7499) (l := rustAllocLabel) (f := rustAllocLabel) (by decide +kernel) rfl this (he href)
  have hm : (reg st3.data .rax, 16 * C) ∈ (reg st3.data .rax, 16 * C) :: own := List.mem_cons_self
  have hnh : (reg st3.data .rax, 16 * C) ∉ hold := fun hx ↦ (List.nodup_cons.mp (own_nodup P3.kept)).1 (hh _ hx)
  let vs3 : List (BitVec 64) := [0, 0, reg st3.data .rax, BitVec.ofNat 64 C, BitVec.ofNat 64 (cnt n 0 - 1)]
  have hrs3 : firstGot.regions (ghosts m0 vs3) = frameReg m0 :: [(reg st3.data .rax, 16)] := rfl
  refine P3.walk H hp firstGot_ok (bs := []) (bd := []) (fs := []) (ms := []) ⟨rfl, rfl, rfl, rfl⟩ hrs3
    (fun r hr ↦ by have := (own_seen H P3.kept hm).part (o := 0) (k := 16) (by simp only; omega) (by decide); rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this; rw [List.mem_singleton.mp hr]; exact this) (List.pairwise_singleton _ _)
    (A.pc.trans g2) ⟨rfl, (A.regs .r13 rfl).trans b5, (A.regs .r12 rfl).trans b6, (A.regs .rbx rfl).trans b4, (A.regs .r14 rfl).trans b3, trivial⟩ trivial (fun _ h ↦ by cases h) trivial ⟨(BitVec.add_zero _).symm, trivial⟩ (fun _ h ↦ by cases h)
    (fun _ h ↦ by cases h) (c := (reg st3.data .rax, 16 * C)) (.inr ⟨hm, hnh⟩) (fun w hw q hq b' n' hb' x hx' ↦ ?_) A.reach ⟨fun st4 G4 _ _ ↦ ?_, fun st4 G4 s4 hlv4 ↦ ?_, trivial⟩
  · simp only [wFirstGot, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · cases hq
    · obtain rfl := List.mem_singleton.mp hq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hb'.symm.trans (show (firstGot.regions (ghosts m0 vs3))[1]? = some (reg st3.data .rax, 16) from rfl)))
      exact Nat.lt_of_lt_of_le hx' (by simp only; omega)
  · exact absurd (of_decide_eq_true (zero_eval G4.conds.1).symm) hx0
  obtain ⟨P4, -⟩ := hlv4 rfl
  obtain ⟨-, f4, -, r4, -, w4⟩ := G4.live rfl
  obtain ⟨-, d1, d2, d3, d4, d5, d6, d7, d8, d9, -⟩ := r4
  obtain ⟨z1, z2, -⟩ := w4
  have f5 : FrSame m0 wrC st.data.dmem st4.data.dmem := f3.into f4 (by decide)
  have kw4 : ∀ {o v : Nat}, o + 8 ≤ 3072 → FW m0 st2.data o v → FW m0 st4.data o v := fun ho h ↦ f4.word rfl ho (kw ho h)
  have dw : ∀ u < 3, FW m0 st4.data (2312 + 8 * u) (dst u).toNat := fun u hu ↦ by
    match u, hu with
    | 0, _ => exact kw4 (by decide) (f2.word rfl (by decide) x2)
    | 1, _ => exact kw4 (by decide) (f2.word rfl (by decide) x3)
    | 2, _ => exact kw4 (by decide) (f2.word rfl (by decide) x4)
  refine tasks_loop (m1 := st4.data) H hp hre hSr hh hn hln ⟨fun u hu ↦ f5.word ((by decide : ∀ u < 3, clear wrC (1416 + 8 * u) = true) u hu) (by omega) (W.1 u hu), f5.word rfl (by decide) W.2.1, f5.word rfl (by decide) W.2.2⟩ stop
    (fun st5 σ5 p5 c5 pc5 P5 V5 o5 l5 fr5 s5 ↦ ?_) _ (j := 1) (t := 0) (i := 0) rfl (by decide) c1 rfl
    ⟨P4, ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9⟩, hx8, by omega, by omega, fun i hi x hxi ↦ ?_, kw4 (by decide) (f2.word rfl (by decide) x1), kw4 (by decide) y2, fun _ _ _ ↦ rfl⟩ (G4.stop _ rfl) s4
  · exact fin st5 σ5 p5 c5 pc5 P5 V5 o5 l5 (fun u hu ↦ fr5.word ((by decide : ∀ u < 3, clear wrK (2312 + 8 * u) = true) u hu) (by omega) (dw u hu)) (f5.into fr5 (by decide)) s5
  · obtain rfl : i = 0 := by omega
    obtain rfl := Option.some.inj ((tasks_get n (t := 0) (i := 0) (by decide) c1).symm.trans hxi)
    have y1 : WordAt st4.data.dmem (reg st3.data .rax + BitVec.ofNat 64 0) 8 0 := z1 _ _ rfl
    have y2 : WordAt st4.data.dmem (reg st3.data .rax + BitVec.ofNat 64 8) 8 0 := z2 _ _ rfl
    exact ⟨ProverAsm.Bus.X64.usizeAt_of_wordAt y1 (by decide), ProverAsm.Bus.X64.usizeAt_of_wordAt y2 (by decide)⟩

end

#guard_axioms tasks_run

end ProverAsm.Bus.X64.Products.Vert
