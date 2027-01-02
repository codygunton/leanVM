module

public import ProverAsm.Bus.X64.Products.Round.Vert.Head
public import ProverAsm.Bus.X64.Products.Round.Vert.TaskCuts
public import ProverAsm.Bus.X64.Products.Round.Vert.Tasks
import ProverAsm.Bus.X64.Products.Kit.Cmp
import ProverAsm.Bus.X64.Products.Two.LoopFacts
import ProverAsm.Bus.X64.Products.Round.WeightsFacts
import ProverAsm.Bus.X64.LayoutTables.Heap
import ProverAsm.Bus.X64.Products.Slots.Outs
import ProverAsm.Bus.X64.Products.Chunks.NextLevel.Head
import ProverAsm.Bus.X64.LayoutTables.Pair.Facts
import ProverAsm.Heavy

/-!
# The vertical fold: the list of the tasks, its steps

`Tk`: the state in the loop that lists the tasks. `store_step` (7520), `push_step` (7559): the next task is written, and the list grows first if it is full.
-/

namespace ProverAsm.Bus.X64.Products.Vert

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverX64V3Clmul.Bus.GkrProveProductsWith (jumpTargets)
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame ProverAsm.Bus.X64.Products.Build

set_option Elab.async false

@[expose] public section

/-- The first `j` tasks are in the list at `p`. -/
def Listed (n : Nat → Nat) (d : DataMem) (p : BitVec 64) (j : Nat) : Prop :=
  ∀ i < j, ∀ x, (vfoldTasks n)[i]? = some x → UsizeAt d (off p (16 * i)) x.1 ∧ UsizeAt d (off p (16 * i + 8)) x.2

/-- **The registers of the loop**: the list `p` of `c` places with `j` tasks; the next task, the group `f` of the tree `t`; `l` tasks of that tree are left. -/
structure ListR (m : MachineData) (p : BitVec 64) (c j l f t : Nat) : Prop where
  rax : reg m .rax = p
  rdi : reg m .rdi = p
  r14 : reg m .r14 = BitVec.ofNat 64 c
  r8 : reg m .r8 = BitVec.ofNat 64 j
  r9 : reg m .r9 = BitVec.ofNat 64 (16 * j + 8)
  rbx : reg m .rbx = BitVec.ofNat 64 l
  rdx : reg m .rdx = BitVec.ofNat 64 f
  r13 : reg m .r13 = BitVec.ofNat 64 t
  r12 : reg m .r12 = BitVec.ofNat 64 (t + 1)

/-- **The state in the loop**, since the memory of `m1`. -/
structure Tk [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (g : ProductsArgs) (m0 : MachineData) (own hold : List (BitVec 64 × Nat)) (d0 : DataMem) (lines : Nat → BitVec 64 × Nat)
    (n : Nat → Nat) (m1 : MachineData) (p : BitVec 64) (c j l f t : Nat) (σ' : RtState) (m : MachineData) : Prop where
  hold : Hold rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0 wrV hold d0 lines (depth m0) ((p, 16 * c) :: own) σ' m
  regs : ListR m p c j l f t
  al : p.toNat % 8 = 0
  le : j ≤ c
  four : 4 ≤ c
  list : Listed n m.dmem p j
  w160 : FW m0 m 160 1152921504606846975
  w224 : FW m0 m 224 9223372036854775800
  frame : FrSame m0 wrK m1.dmem m.dmem

end

public section

section
variable [Kraken.Labels] {env : Env} {a e : Sym} {n l : Nat}

theorem shl4_eval {c : Nat} (h : e.eval env = BitVec.ofNat 64 c) : (Sym.bin .shl .W64 e (.lit 4)).eval env = BitVec.ofNat 64 (16 * c) := by
  show BinOp.apply .shl .W64 (e.eval env) (BitVec.ofNat 64 4) = _
  rw [h, Round.shl_apply _ (by decide), BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 4 = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_mul, Nat.mul_comm]

theorem less1_eval (h : e.eval env = BitVec.ofNat 64 l) (h0 : 0 < l) : (less1 e).eval env = BitVec.ofNat 64 (l - 1) := by
  show BinOp.apply .sub .W64 (e.eval env) (BitVec.ofNat 64 1) = _
  rw [h, Round.sub_apply]
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
  rw [BitVec.ofNat_add, BitVec.add_sub_cancel, Nat.add_sub_cancel]

theorem plus1_eval (h : e.eval env = BitVec.ofNat 64 l) (hl : l + 1 < 2 ^ 64) : (plus1 e).eval env = BitVec.ofNat 64 (l + 1) := by
  have e1 : (plus1 e).eval env = if CmpOp.eq.apply .W64 (BinOp.apply .add .W64 (e.eval env) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) then BitVec.ofNat 64 18446744073709551615 else BinOp.apply .add .W64 (e.eval env) (BitVec.ofNat 64 1) := rfl
  rw [e1, h, Lin.add_apply, ← BitVec.ofNat_add, cmp_eq hl (by decide) rfl, decide_eq_false (by omega), ite_eq_right (by decide)]

theorem tasksUp_eval {m : Sym} {n' : Nat} (h : e.eval env = BitVec.ofNat 64 n) (h' : m.eval env = BitVec.ofNat 64 n') (hm : n' % 32 = n % 32) (hn : n < 2 ^ 63) : (tasksUp e m).eval env = BitVec.ofNat 64 ((n + 31) / 32) := by
  have h1 : (Sym.bin .and .W32 m (.lit 31)).eval env = BitVec.ofNat 64 (n' % 2 ^ 5) := and32_eval (k := 5) h' (by decide)
  have e0 : (tasksUp e m).eval env = BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BinOp.apply .shr .W64 (e.eval env) (BitVec.ofNat 64 5)) (BitVec.ofNat 64 18446744073709551615))
      (if CmpOp.ult.apply .W64 ((Sym.bin .and .W32 m (.lit 31)).eval env) (BitVec.ofNat 64 1) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) := rfl
  rw [e0, h1, h, Round.shr_apply _ (by decide), Round.sub_apply, Round.sub_apply, cmp_ult (by omega) (by decide) rfl]
  refine Round.ofNat_of_toNat ?_
  by_cases h0 : n' % 2 ^ 5 < 1
  · rw [decide_eq_true h0, ite_eq_left rfl, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  · rw [decide_eq_false h0, ite_eq_right (by decide), BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega

theorem trunc_eval (h : e.eval env = BitVec.ofNat 64 n) : (Sym.un .trunc .W32 e).eval env = BitVec.ofNat 64 (n % 2 ^ 32) := by
  show BitVec.setWidth 64 (BitVec.setWidth 32 (e.eval env)) = _
  rw [h]
  refine Round.ofNat_of_toNat ?_
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem above_eval {b : Sym} {x y : Nat} (h : a.eval env = BitVec.ofNat 64 x) (h' : b.eval env = BitVec.ofNat 64 y) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : (above a b).eval env = decide (y < x) := by
  show (!CmpOp.ult.apply .W64 (a.eval env) (b.eval env) && !CmpOp.eq.apply .W64 (a.eval env) (b.eval env)) = _
  rw [h, h', cmp_ult hx hy rfl, cmp_eq hx hy rfl, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

omit [Kraken.Labels] in
private theorem byte_or (x y : BitVec 64) : BitVec.setWidth 8 (BinOp.apply .or .W8 (BinOp.apply .merge .W8 x (BitVec.ofNat 64 0)) (BinOp.apply .merge .W8 y (BitVec.ofNat 64 0))) = 0#8 := by
  show BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 8 (BitVec.replaceLow x (BitVec.setWidth 8 (BitVec.ofNat 64 0))) ||| BitVec.setWidth 8 (BitVec.replaceLow y (BitVec.setWidth 8 (BitVec.ofNat 64 0))))) = _
  unfold BitVec.replaceLow
  bv_decide

/-- Neither of the two tests holds. -/
theorem either_no {x b y c d : Sym} (h1 : (above a b).eval env = false) (h2 : (above c d).eval env = false) : (eitherC x a b y c d).eval env = false := by
  have e0 : (eitherC x a b y c d).eval env = !CmpOp.eq.apply .W8 (BinOp.apply .or .W8 (BinOp.apply .merge .W8 (x.eval env) (if (above a b).eval env then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
      (BinOp.apply .merge .W8 (y.eval env) (if (above c d).eval env then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))) (BitVec.ofNat 64 0) := rfl
  rw [e0, h1, h2, ite_eq_right (by decide)]
  show (!(BitVec.setWidth 8 _ == BitVec.setWidth 8 (BitVec.ofNat 64 0))) = false
  rw [byte_or]
  rfl

end

/-- A word at the same place of a moved block. -/
theorem usize_copy {d d' : DataMem} {p p' : BitVec 64} {k o v : Nat} (h : UsizeAt d (off p o) v) (hc : BytesAt d' p' (NativeRustcX64.bytesOf d p k)) (ho : o + 8 ≤ k) : UsizeAt d' (off p' o) v := by
  refine ProverAsm.Bus.X64.LayoutTables.UsizeAt.move h fun i hi ↦ ?_
  have hlen : (NativeRustcX64.bytesOf d p k).length = k := by simp [NativeRustcX64.bytesOf]
  have h1 := hc (o + i) (by rw [hlen]; omega)
  have h2 : (d.get? (off p o + BitVec.ofNat 64 i)).isSome := by
    have := WordAt.get? (wordAt_of_usizeAt h) hi
    rw [this]; rfl
  have e1 : ∀ b : BitVec 64, off b o + BitVec.ofNat 64 i = b + BitVec.ofNat 64 (o + i) := fun b ↦ by rw [off, BitVec.add_assoc, BitVec.ofNat_add]
  rw [e1] at h2 ⊢
  rw [e1, h1]
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h2
  rw [hb]
  rfl

/-- The ghosts of the list, from 18 on. -/
@[expose] def tkG (p : BitVec 64) (c j l f : Nat) (xs : List (BitVec 64)) : List (BitVec 64) :=
  [0, 0, p, BitVec.ofNat 64 c, BitVec.ofNat 64 j, BitVec.ofNat 64 (16 * j + 8), BitVec.ofNat 64 l, BitVec.ofNat 64 f] ++ xs

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 m1 : MachineData} {k : Nat} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat}
  {Q : MachineState → Prop} {own hold : List (BitVec 64 × Nat)} {d0 : DataMem} {n : Nat → Nat} {p : BitVec 64} {c j l f t : Nat}

local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0
local notation "Tk'" => Tk rt S σ T pool wp tb cell sc g m0 own hold d0 lines n m1

/-- The list's block is a small one. -/
theorem Tk.small {m : MachineData} (h : Tk' p c j l f t σ' m) : 16 * c < 2 ^ 61 ∧ NoWrap p (16 * c) ∧ p ≠ 0 := by
  have h1 := h.hold.kept.la.2.2 _ (h.hold.kept.own.live (p, 16 * c) List.mem_cons_self)
  have h2 := own_live h.hold.kept (b := (p, 16 * c)) List.mem_cons_self
  exact ⟨h1.2.2.2.1.trans (by decide), h2.2.1, h2.2.2.1⟩

/-- The list's block is none of the blocks that stay. -/
theorem Tk.fresh {m : MachineData} (h : Tk' p c j l f t σ' m) (hh : ∀ b ∈ hold, b ∈ own) : (p, 16 * c) ∉ hold := fun hx ↦
  (List.nodup_cons.mp (own_nodup h.hold.kept)).1 (hh _ hx)

set_option maxHeartbeats 1000000 in
/-- **The next task is written** (7520 to 7526). -/
theorem store_step (H : Home') (hp : Placed productsCode k) (hh : ∀ b ∈ hold, b ∈ own) (h : Tk' p c j l f t σ' st.data) (hpc : st.pc = Host.addrOf (k + 7520)) (hj : j < c) (ht : t < 3) (hf : f < 2 ^ 60) (hx : (vfoldTasks n)[j]? = some (t, f))
    (hs : Reaches s0 st) (cont : ∀ st', st'.pc = Host.addrOf (k + 7526) → Tk' p c (j + 1) l (f + 32) t σ' st'.data → Reaches s0 st' → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  obtain ⟨c61, hw, -⟩ := h.small
  have hm : (p, 16 * c) ∈ (p, 16 * c) :: own := List.mem_cons_self
  have R := h.regs
  let vs := tkG p c j l f [BitVec.ofNat 64 t, BitVec.ofNat 64 (t + 1), off p (16 * j)]
  have hrs : store.regions (ghosts m0 vs) = frameReg m0 :: [(off p (16 * j), 16)] := rfl
  have hb1 : (off p (16 * j)).toNat = p.toNat + 16 * j := toNat_add_ofNat _ _ (by unfold NoWrap at hw; omega)
  refine h.hold.walk H hp store_ok (bs := []) (bd := []) (fs := []) (ms := []) ⟨rfl, rfl, rfl, rfl⟩ hrs (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact (own_seen H h.hold.kept hm).part (by simp only; omega) (by decide)) (List.pairwise_singleton _ _) hpc
    ⟨R.r13, R.r12, R.rax, R.rdi, R.r14, R.r8, R.r9, R.rbx, R.rdx, trivial⟩ trivial (fun _ h ↦ by cases h) trivial ⟨?_, trivial⟩ (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (c := (p, 16 * c)) (.inr ⟨hm, h.fresh hh⟩) (fun w hw' q hq b' n' hb' x hx' ↦ ?_) hs
    ⟨fun st1 G s1 hl ↦ ?_, trivial⟩
  · show p + BitVec.ofNat 64 (16 * j + 8) = (off p (16 * j)) + BitVec.ofInt 64 8
    rw [off, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  · obtain rfl := List.mem_singleton.mp hw'
    obtain rfl := List.mem_singleton.mp hq
    have e := (Option.some.inj (hb'.symm.trans (show (store.regions (ghosts m0 vs))[1]? = some (off p (16 * j), 16) from rfl)))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact inRange_of_off (by unfold NoWrap at hw; omega) (by omega) hx'
  obtain ⟨P1, -⟩ := hl rfl
  obtain ⟨-, f1, o1, r1, -, w1⟩ := G.live rfl
  obtain ⟨-, a1, a2, a3, a4, a5, a6, a7, a8, a9, -⟩ := r1
  obtain ⟨x1, x2, -⟩ := w1
  have same : ∀ i < 16 * j, st1.data.dmem.get? (p + BitVec.ofNat 64 i) = st.data.dmem.get? (p + BitVec.ofNat 64 i) := fun i hi ↦ by
    have hq : InRange p (16 * c) (p + BitVec.ofNat 64 i) := inRange_lt' (by omega)
    refine o1 _ (h.hold.kept.own_stk H hm hq) fun q hq b' n' hb' hx' ↦ ?_
    obtain rfl := List.mem_singleton.mp hq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hb'.symm.trans (show (store.regions (ghosts m0 vs))[1]? = some (off p (16 * j), 16) from rfl)))
    rw [hb1, toNat_add_ofNat _ _ (by unfold NoWrap at hw; omega)] at hx'
    simp only at hx'
    omega
  refine cont st1 (G.stop _ rfl) ⟨P1, ⟨a1, a2, a3, ?_, ?_, a6, ?_, a8, a9⟩, h.al, hj, h.four, fun i hi x hxi ↦ ?_, f1.word rfl (by decide) h.w160, f1.word rfl (by decide) h.w224, h.frame.into f1 (by decide)⟩ s1
  · exact a4.trans (by show BinOp.apply .add .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 1) = _; rw [Lin.add_apply, ← BitVec.ofNat_add])
  · exact a5.trans (by show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (BitVec.ofNat 64 (16 * j + 8)) = _; rw [Lin.add_apply, ← BitVec.ofNat_add]; congr 1; omega)
  · exact a7.trans (by show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (BitVec.ofNat 64 f) = _; rw [Lin.add_apply, ← BitVec.ofNat_add]; congr 1; omega)
  · by_cases hij : i = j
    · subst hij
      obtain rfl := Option.some.inj (hx.symm.trans hxi)
      have y1 : WordAt st1.data.dmem (off p (16 * i) + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 t).toNat := x1 _ _ rfl
      have y2 : WordAt st1.data.dmem (off p (16 * i) + BitVec.ofNat 64 8) 8 (BitVec.ofNat 64 f).toNat := x2 _ _ rfl
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at y1
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), off, BitVec.add_assoc, ← BitVec.ofNat_add] at y2
      exact ⟨ProverAsm.Bus.X64.usizeAt_of_wordAt y1 (by omega), ProverAsm.Bus.X64.usizeAt_of_wordAt y2 (by omega)⟩
    · obtain ⟨z1, z2⟩ := h.list i (by omega) x hxi
      have mv : ∀ {o v : Nat}, o + 8 ≤ 16 * j → UsizeAt st.data.dmem (off p o) v → UsizeAt st1.data.dmem (off p o) v := fun ho hu ↦ ProverAsm.Bus.X64.UsizeAt.of_eq hu fun i hi ↦ by
        rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact same _ (by omega)
      exact ⟨mv (by omega) z1, mv (by omega) z2⟩

/-- **The allocator has refused**, and the exit's call is next: from a walk `A` that knows nothing but a word of the frame. -/
theorem err_run (H : Home') (hp : Placed productsCode k) {A : Cut2} {ret : Nat} (hw : walkOk productsCode jumpTargets [] A (errW ret) = true ∧ staysB [(0, 3072)] (errW ret) = true) {xs : List (Reg64 × Sym)} {fs : List (Nat × Sym)}
    (hA : A.regs = (.rsp, .ptr 0 8) :: xs ∧ A.words = (fs.map fun x ↦ fw x.1 x.2) ++ [] ∧ A.bounds = frameBounds [] ++ [] ∧ boundsOk [] = true) (ha : A.labels = [] ∧ A.aliases = [] ∧ A.vregs = []) (hrs : A.regions (ghosts m0 []) = frameReg m0 :: [])
    {L : List (Nat × Nat)} (P : Hold rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0 L hold d0 lines (depth m0) own σ' st.data) (hpc : st.pc = Host.addrOf (k + A.i))
    (hx : AllOf (fun p : Reg64 × Sym ↦ reg st.data p.1 = p.2.eval (A.envAt k (ghosts m0 []) st.data)) xs) (hf : AllOf (fun x : Nat × Sym ↦ WordAt st.data.dmem (gf m0 x.1) 8 (x.2.eval (A.envAt k (ghosts m0 []) st.data)).toNat) fs) {s1 : MachineState} (hs : Reaches s1 st)
    (stop : ∀ st', Reaches s1 st' → (Host.refuses → RefusedExit st') → Q st') : Eventually (step1 Host.exe) Q st := by
  have P0 : Hold rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0 [(0, 3072)] [] st.data.dmem lines (depth m0) own σ' st.data := Hold.start P.kept P.rbp fun _ h ↦ by cases h
  refine P0.walk H hp hw (bs := []) (bd := []) hA hrs (fun _ h ↦ by cases h) .nil hpc hx hf (fun _ h ↦ by cases h) (by rw [ha.1]; trivial) (by rw [ha.2.1]; trivial) (fun _ h ↦ by rw [ha.2.2] at h; cases h) (fun _ h ↦ by cases h) (c := (0, 0)) (.inl rfl)
    (fun w hw' q hq ↦ by rw [List.mem_singleton.mp hw'] at hq; cases hq) hs ⟨fun st1 G hs1 _ ↦ .done _ (stop _ hs1 fun hr ↦ .inl ⟨(G.stop _ rfl).1, ?_, hr⟩), trivial⟩
  rw [(G.live rfl).2.2.2.1.1]
  show BitVec.ofNat 64 8 ≠ 0
  decide

set_option maxHeartbeats 2000000 in
/-- **The next task** (7559 to 7526): it is written, after the list has grown if it is full. -/
theorem push_step (H : Home') (hp : Placed productsCode k) (hre : RustReallocSpec rt Sr) (hSr : Sr + 3184 ≤ S) (hh : ∀ b ∈ hold, b ∈ own) (h : Tk' p c j l f t σ' st.data) (hpc : st.pc = Host.addrOf (k + 7559)) (ht : t < 3) (hl : 0 < l) (hl' : l < 2 ^ 48) (hf : f < 2 ^ 60)
    (hx : (vfoldTasks n)[j]? = some (t, f)) (hs : Reaches s0 st) (stop : ∀ st', ProductsRefused k s0 st' → Q st')
    (cont : ∀ st' σ'' p' c', st'.pc = Host.addrOf (k + 7526) → Tk' p' c' (j + 1) (l - 1) (f + 32) t σ'' st'.data → Reaches s0 st' → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  obtain ⟨c61, hw, -⟩ := h.small
  have h4 := h.four
  have hle := h.le
  have R := h.regs
  let vs := tkG p c j l f [BitVec.ofNat 64 t, BitVec.ofNat 64 (t + 1)]
  have hrs : push.regions (ghosts m0 vs) = frameReg m0 :: [] := rfl
  have el : (less1 (.var 24)).eval (push.envAt k (ghosts m0 vs) st.data) = BitVec.ofNat 64 (l - 1) := less1_eval rfl hl
  have ep : (plus1 (less1 (.var 24))).eval (push.envAt k (ghosts m0 vs) st.data) = BitVec.ofNat 64 l := (plus1_eval el (by omega)).trans (by rw [Nat.sub_add_cancel hl])
  have em : moreS.eval (push.envAt k (ghosts m0 vs) st.data) = BitVec.ofNat 64 (c + l) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 c) ((plus1 (less1 (.var 24))).eval _) = _
    rw [ep, Lin.add_apply, ← BitVec.ofNat_add]
  have e2 : (Sym.bin .add .W64 (.var 21) (.var 21)).eval (push.envAt k (ghosts m0 vs) st.data) = BitVec.ofNat 64 (c + c) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 c) = _
    rw [Lin.add_apply, ← BitVec.ofNat_add]
  have ew : wantS.eval (push.envAt k (ghosts m0 vs) st.data) = BitVec.ofNat 64 (max (c + l) (c + c)) := by
    show (if (above moreS (.bin .add .W64 (.var 21) (.var 21))).eval _ then moreS.eval _ else (Sym.bin .add .W64 (.var 21) (.var 21)).eval _) = _
    rw [above_eval em e2 (by omega) (by omega), em, e2]
    by_cases hc : c + c < c + l
    · rw [decide_eq_true hc, ite_eq_left rfl, Nat.max_eq_left (by omega)]
    · rw [decide_eq_false hc, ite_eq_right (by decide), Nat.max_eq_right (by omega)]
  refine h.hold.walk H hp push_ok (bs := []) (bd := []) (fs := [(160, .lit 1152921504606846975), (224, .lit 9223372036854775800)]) (ms := []) ⟨rfl, rfl, rfl, rfl⟩ hrs (fun _ h ↦ by cases h) .nil hpc
    ⟨R.r13, R.r12, R.rax, R.rdi, R.r14, R.r8, R.r9, R.rbx, R.rdx, trivial⟩ ⟨h.w160, h.w224, trivial⟩ (fun _ h ↦ by cases h) trivial trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (c := (0, 0)) (.inl rfl) (fun w hw q hq ↦ ?_) hs
    ⟨fun st1 G s1 hlv ↦ ?_, fun st1 G _ _ ↦ ?_, fun st1 G s1 hlv ↦ ?_, fun st1 G _ _ ↦ ?_, trivial⟩
  · simp only [wPush, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> cases hq
  · -- There is a place.
    obtain ⟨P1, -⟩ := hlv rfl
    obtain ⟨-, f1, o1, r1, -⟩ := G.live rfl
    obtain ⟨-, a1, a2, a3, a4, a5, a6, a7, a8, a9, -⟩ := r1
    have hne : j ≠ c := fun e ↦ by
      have hc : (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 c)) = true := G.conds.1
      rw [cmp_eq (by omega) (by omega) rfl, decide_eq_true e] at hc
      exact absurd hc (by decide)
    have mem : ∀ b ∈ (p, 16 * c) :: own, ∀ q, InRange b.1 b.2 q → st1.data.dmem.get? q = st.data.dmem.get? q := fun b hb q hq ↦ o1 q (h.hold.kept.own_stk H hb hq) fun _ h ↦ by cases h
    refine store_step H hp hh (c := c) (l := l - 1) (f := f) ⟨P1, ⟨a1, a2, a3, a4, a5, a6.trans el, a7, a8, a9⟩, h.al, h.le, h.four, fun i hi x hxi ↦ ?_, f1.word rfl (by decide) h.w160, f1.word rfl (by decide) h.w224, h.frame.into f1 (by decide)⟩ (G.stop _ rfl) (by omega) ht hf hx s1
      fun st2 p2 h2 s2 ↦ cont st2 σ' p c p2 h2 s2
    obtain ⟨z1, z2⟩ := h.list i hi x hxi
    have mv : ∀ {o v : Nat}, o + 8 ≤ 16 * c → UsizeAt st.data.dmem (off p o) v → UsizeAt st1.data.dmem (off p o) v := fun ho hu ↦ ProverAsm.Bus.X64.UsizeAt.of_eq hu fun i hi ↦
      mem _ List.mem_cons_self _ (by rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_lt' (by simp only; omega))
    exact ⟨mv (by omega) z1, mv (by omega) z2⟩
  · exfalso
    have hc : CmpOp.addC.apply .W64 (BitVec.ofNat 64 c) ((plus1 (less1 (.var 24))).eval (push.envAt k (ghosts m0 vs) st.data)) = true := G.conds.1
    rw [ep, ProverAsm.Bus.X64.Products.NextLevelTramp.addC_ofNat (by omega)] at hc
    exact absurd hc (by decide)
  rotate_left
  · exfalso
    have hc : (!CmpOp.ult.apply .W64 (wantS.eval (push.envAt k (ghosts m0 vs) st.data)) (BitVec.ofNat 64 5)) = false := G.conds.1
    rw [ew, cmp_ult (by omega) (by decide) rfl, decide_eq_false (by omega)] at hc
    exact absurd hc (by decide)
  -- The list grows.
  obtain ⟨P1, -⟩ := hlv rfl
  obtain ⟨-, f1, o1, r1, w1, -⟩ := G.live rfl
  obtain ⟨-, a1, a2, a3, a4, a5, a6, a7, -⟩ := r1
  obtain ⟨y1, y2, y3, -⟩ := w1
  dsimp only at y1 y2 y3
  rw [el] at y1
  have hjc : j = c := by
    have hc : (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 c)) = false := G.conds.2.1
    rw [cmp_eq (by omega) (by omega) rfl] at hc
    simpa using hc
  generalize hD : max (c + l) (c + c) = D at ew
  let vs1 := tkG p c j (l - 1) f [BitVec.ofNat 64 t, BitVec.ofNat 64 (t + 1), BitVec.ofNat 64 D, BitVec.ofNat 64 D, reg st1.data .rcx]
  have hrs1 : ask.regions (ghosts m0 vs1) = frameReg m0 :: [] := rfl
  have shD : (Sym.bin .shl .W64 (.var 29) (.lit 4)).eval (ask.envAt k (ghosts m0 vs1) st1.data) = BitVec.ofNat 64 (16 * D) := shl4_eval rfl
  refine P1.walk H hp ask_ok (bs := []) (bd := []) (fs := [(160, .lit 1152921504606846975), (224, .lit 9223372036854775800), (40, .var 24), (48, .var 26), (96, .var 27)]) (ms := []) ⟨rfl, rfl, rfl, rfl⟩ hrs1 (fun _ h ↦ by cases h) .nil (G.stop _ rfl)
    ⟨a1.trans ew, a2.trans ew, a3, a4, a5, a6, a7, rfl, trivial⟩ ⟨f1.word rfl (by decide) h.w160, f1.word rfl (by decide) h.w224, y1, y2, y3, trivial⟩ (fun _ h ↦ by cases h) trivial trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (c := (0, 0)) (.inl rfl)
    (fun w hw q hq ↦ ?_) s1 ⟨fun st2 G2 _ _ ↦ ?_, fun st2 G2 s2 hlv2 ↦ ?_, trivial⟩
  · simp only [wAsk, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> cases hq
  · exfalso
    have hc : askC.eval (ask.envAt k (ghosts m0 vs1) st1.data) = true := G2.conds.1
    have : askC.eval (ask.envAt k (ghosts m0 vs1) st1.data) = false := either_no ((above_eval shD (y := 9223372036854775800) rfl (by omega) (by decide)).trans (decide_eq_false (by omega)))
      ((above_eval (x := D) (y := 1152921504606846975) rfl rfl (by omega) (by decide)).trans (decide_eq_false (by omega)))
    rw [this] at hc
    exact absurd hc (by decide)
  obtain ⟨P2, -⟩ := hlv2 rfl
  obtain ⟨-, f2, o2, r2, w2, -⟩ := G2.live rfl
  obtain ⟨-, b1, b2, b3, b4, b5, b6, b7, -⟩ := r2
  obtain ⟨g1, g2⟩ := G2.stop _ rfl
  have f12 : FrSame m0 [(40, 64), (96, 104), (128, 136)] st.data.dmem st2.data.dmem := (f1.mono (by decide)).into f2 (by decide)
  have mem : ∀ q, InRange p (16 * c) q → st2.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    (o2 q (P1.kept.own_stk H List.mem_cons_self hq) fun _ h ↦ by cases h).trans (o1 q (h.hold.kept.own_stk H List.mem_cons_self hq) fun _ h ↦ by cases h)
  have nat : ∀ {v : Nat}, v < 2 ^ 64 → (BitVec.ofNat 64 v).toNat = v := fun h ↦ by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  let vs3 (q : BitVec 64) : List (BitVec 64) := [0, 0, q, BitVec.ofNat 64 D, BitVec.ofNat 64 j, BitVec.ofNat 64 (16 * j + 8), BitVec.ofNat 64 (l - 1), BitVec.ofNat 64 f, BitVec.ofNat 64 t, BitVec.ofNat 64 (t + 1)]
  have back : ∀ (st3 : MachineState) (σ3 : RtState) (own' : List (BitVec 64 × Nat)), Hold rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0 wrV hold d0 lines (depth m0) own' σ3 st3.data → ∀ {kp : List (BitVec 64 × Nat)},
      After m0 (Kit.written g m0) s0 st2 rustReallocLabel [] kp st3 → (reg st3.data .rax = 0 → ∀ st', Reaches st3 st' → (Host.refuses → RefusedExit st') → Q st') →
      (reg st3.data .rax ≠ 0 → ∀ st4, st4.pc = Host.addrOf (k + 7520) → Hold rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0 wrV hold d0 lines (depth m0) own' σ3 st4.data → ListR st4.data (reg st3.data .rax) D j (l - 1) f t →
        FrSame m0 [] st3.data.dmem st4.data.dmem → (∀ b ∈ own', ∀ q, InRange b.1 b.2 q → st4.data.dmem.get? q = st3.data.dmem.get? q) → Reaches st3 st4 → Eventually (step1 Host.exe) Q st4) → Eventually (step1 Host.exe) Q st3 := fun st3 σ3 own' P3 kp A bad good ↦ by
    have hrs3 : grown.regions (ghosts m0 (vs3 (reg st3.data .rax))) = frameReg m0 :: [] := rfl
    have kw : ∀ {o v : Nat}, o + 8 ≤ 3072 → FW m0 st2.data o v → FW m0 st3.data o v := fun ho h ↦ A.frame.word rfl ho h
    refine P3.walk H hp grown_ok (bs := []) (bd := []) (fs := [(40, .var 24), (56, .var 25), (48, .var 26), (96, .var 27)]) (ms := []) ⟨rfl, rfl, rfl, rfl⟩ hrs3 (fun _ h ↦ by cases h) .nil (A.pc.trans g2)
      ⟨rfl, (A.regs .rbx rfl).trans b5, (A.regs .r12 rfl).trans b6, (A.regs .r13 rfl).trans b7, trivial⟩
      ⟨kw (by decide) (f2.word rfl (by decide) y1), kw (by decide) w2.1, kw (by decide) (f2.word rfl (by decide) y2), kw (by decide) (f2.word rfl (by decide) y3), trivial⟩ (fun _ h ↦ by cases h) trivial trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
      (c := (0, 0)) (.inl rfl) (fun w hw q hq ↦ ?_) (Reaches.refl st3) ⟨fun st4 G4 s4 hlv4 ↦ ?_, fun st4 G4 s4 hlv4 ↦ ?_, trivial⟩
    · simp only [wGrown, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> cases hq
    · obtain ⟨P4, -⟩ := hlv4 rfl
      have h0 : reg st3.data .rax = 0 := by
        have hc : (!(zero (.var 20)).eval (grown.envAt k (ghosts m0 (vs3 (reg st3.data .rax))) st3.data)) = false := G4.conds.1
        rw [Bool.not_eq_false'] at hc
        exact of_decide_eq_true (zero_eval hc).symm
      exact err_run H hp noGrow_ok (xs := []) (fs := []) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl P4 (G4.stop _ rfl) trivial trivial s4 (bad h0)
    · obtain ⟨P4, -⟩ := hlv4 rfl
      obtain ⟨-, f4, o4, r4, -⟩ := G4.live rfl
      obtain ⟨-, d1, d2, d3, d4, d5, d6, d7, d8, d9, -⟩ := r4
      have h0 : reg st3.data .rax ≠ 0 := by
        have hc : (!(zero (.var 20)).eval (grown.envAt k (ghosts m0 (vs3 (reg st3.data .rax))) st3.data)) = true := G4.conds.1
        rw [Bool.not_eq_true'] at hc
        exact of_decide_eq_false (zero_eval hc).symm
      exact good h0 st4 (G4.stop _ rfl) P4 ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ f4 (fun b hb q hq ↦ o4 q (P3.kept.own_stk H hb hq) fun _ h ↦ by cases h) s4
  refine P2.rust_realloc H hre hSr (c := (p, 16 * c)) (n := 16 * D) (h.fresh hh) g1 b1 (by rw [b2, shl4_eval (c := c) rfl]; exact nat (by omega)) (by rw [b3]; rfl) (by rw [b4, shD]; exact nat (by omega)) (by omega) s2 (fun st3 σ3 hx0 href P3 A ↦ ?_) fun st3 σ3 hx0 hx8 hcp P3 A ↦ ?_
  · refine back st3 σ3 _ P3 A (fun _ st' s' he ↦ stop st' ?_) fun hx ↦ absurd hx0 hx
    have := A.answered (· = 0) hx0 st' s'
    rw [g2] at this
    exact lib_stop (i := 7596) (l := rustReallocLabel) (f := rustReallocLabel) (by decide +kernel) rfl this (he href)
  · refine back st3 σ3 _ P3 A (fun hx ↦ absurd hx hx0) fun _ st4 pc4 P4 R4 f4 o4 s4 ↦ ?_
    have fr : FrSame m0 [(40, 64), (96, 104), (128, 136)] st.data.dmem st4.data.dmem := (f12.into A.frame (by unfold within; rfl)).into f4 (by unfold within; rfl)
    refine store_step H hp hh (c := D) (l := l - 1) (f := f) ⟨P4, R4, hx8, by omega, by omega, fun i hi x hxi ↦ ?_, fr.word rfl (by decide) h.w160, fr.word rfl (by decide) h.w224, h.frame.into fr (by decide)⟩ pc4 (by omega) ht hf hx (A.reach.trans s4)
      fun st5 p5 h5 s5 ↦ cont st5 σ3 _ D p5 h5 s5
    obtain ⟨z1, z2⟩ := h.list i hi x hxi
    rw [show min (16 * c) (16 * D) = 16 * c by omega] at hcp
    have mv : ∀ {o v : Nat}, o + 8 ≤ 16 * c → UsizeAt st.data.dmem (off p o) v → UsizeAt st4.data.dmem (off (reg st3.data .rax) o) v := fun {o v} ho hu ↦ by
      have h2 : UsizeAt st2.data.dmem (off p o) v := ProverAsm.Bus.X64.UsizeAt.of_eq hu fun i hi ↦ mem _ (by rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_lt' (by omega))
      exact ProverAsm.Bus.X64.UsizeAt.of_eq (usize_copy h2 hcp ho) fun i hi ↦ o4 _ List.mem_cons_self _ (by rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_lt' (by simp only; omega))
    exact ⟨mv (by omega) z1, mv (by omega) z2⟩

end

end

#guard_axioms push_step

end ProverAsm.Bus.X64.Products.Vert
