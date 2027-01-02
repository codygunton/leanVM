module

public import ProverAsm.Bus.X64.Products.Build.State
public import ProverAsm.Bus.X64.Products.Build.Hold
public import ProverAsm.Bus.X64.Products.Build.Wants
import ProverAsm.Bus.X64.Products.Build.Fill
import ProverAsm.Bus.X64.Products.Kit.WalkRo
import ProverAsm.Bus.X64.Products.Kit.Cmp
import ProverAsm.Bus.X64.Products.Begin.Copy
import all ProverAsm.Bus.X64.Products.Begin.Copy
import ProverAsm.Bus.X64.LayoutTables.Pair.Facts
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# A tree's levels: the `Vec` of empty levels (310 to 510)

- `Cx`: what each stretch of this part has of the call and its callees.
- `tab_seen`: a constant of the function. `refusedAt`: a refused allocation of a stretch.
- `to_asked`, `to_empty`: from a tree's head, the block of the levels' `Vec` is there, and then it has `D + 1` empty ones. The tree's `Leaves` are in registers and the frame (`Args`, `Filled`).
-/

namespace ProverAsm.Bus.X64.Products.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame
open ProverAsm.Bus.X64.Products.Begin (eq64 ult64)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open ProverX64V3Clmul.Bus.GkrProveProductsWith (jumpTargets)

set_option Elab.async false

@[expose] public section

/-- **What each stretch has** of the call, of `malloc` and of `free`. -/
structure Cx [Host] (rt : Runtime) (S Sr : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (g : ProductsArgs) (m0 : MachineData) (k : Nat) : Prop where
  home : Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0
  call : ProductsCall rt S σ T pool wp tb cell sc g m0
  placed : Placed productsCode k
  mal : MallocSpec rt Sr
  fre : FreeSpec rt Sr
  room : Sr + 3184 ≤ S
  pos : 0 < g.D
  ro : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 readOnly

/-- The twelve words of a `Leaves`. -/
def field (b : LeavesBufs) (l : LeafVecs) (i : Nat) : Nat :=
  [b.values.2, b.values.1.toNat, l.values.length, b.fours.2, b.fours.1.toNat, l.fours.length, b.sixteens.2, b.sixteens.1.toNat, l.sixteens.length, b.ones.2, b.ones.1.toNat, l.ones.length].getD i 0

/-- **The tree's `Leaves` as the code holds them**, and the address of the levels' `Vec`. -/
structure Args (g : ProductsArgs) (m0 : MachineData) (u : Fin 3) (P : BitVec 64) (m : MachineData) : Prop where
  r15 : reg m .r15 = BitVec.ofNat 64 (g.leaves u).values.length
  r14 : reg m .r14 = BitVec.ofNat 64 (g.leaves u).fours.length
  rbx : reg m .rbx = BitVec.ofNat 64 (2 ^ 59)
  w224 : FW m0 m 224 (g.bufs u).values.2
  w96 : FW m0 m 96 (g.bufs u).values.1.toNat
  w160 : FW m0 m 160 (g.bufs u).fours.2
  w40 : FW m0 m 40 (g.bufs u).fours.1.toNat
  w48 : FW m0 m 48 (g.bufs u).sixteens.1.toNat
  w56 : FW m0 m 56 (g.leaves u).sixteens.length
  w512 : FW m0 m 512 (g.bufs u).ones.2
  w80 : FW m0 m 80 (g.bufs u).ones.1.toNat
  w464 : FW m0 m 464 P.toNat
  w352 : FW m0 m 352 (96 * (u.val + 1))
  al : P.toNat % 8 = 0

/-- The same once that `Vec` has its empty levels. -/
structure Filled (g : ProductsArgs) (m0 : MachineData) (u : Fin 3) (P : BitVec 64) (m : MachineData) : Prop extends Args g m0 u P m where
  r13 : reg m .r13 = P
  r12 : reg m .r12 = BitVec.ofNat 64 (g.bufs u).sixteens.2
  w1472 : FW m0 m 1472 (g.D + 1)
  w1480 : FW m0 m 1480 P.toNat
  w1488 : FW m0 m 1488 (g.D + 1)

end

public section

theorem nat64 {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem word_lt {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) : v < 2 ^ 64 := by
  rw [← h.2]; exact wordOf_lt_pow _ _ 8

theorem and_self_zero (x : BitVec 64) {b : Bool} (h : CmpOp.eq.apply .W64 (BinOp.and.apply .W64 x x) (BitVec.ofNat 64 0) = b) : b = decide (x = 0) := by
  have e : BinOp.and.apply .W64 x x = x := by simp [BinOp.apply, low, ext]
  rw [e] at h
  exact eq64 h

theorem align_ok [Kraken.Labels] {env : Env} {r : Nat} {b : BitVec 64} {a : Nat} (hb : env.base r = b) (ha : b.toNat % 32 = 0 ∧ a = 32 ∨ b.toNat % 16 = 0 ∧ a = 16) : ((alignFact r a).1.eval env).toNat < (alignFact r a).2 := by
  rcases ha with ⟨ha, rfl⟩ | ⟨ha, rfl⟩
  · simp only [alignFact, Sym.eval, BinOp.apply, hb]
    simp [ext, low, Width.bits]
    rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  · simp only [alignFact, Sym.eval, BinOp.apply, hb]
    simp [ext, low, Width.bits]
    rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega

/-- The words of a `Leaves` in memory. -/
theorem leaf_words {d : DataMem} {a : BitVec 64} {b : LeavesBufs} {l : LeafVecs} {t : Nat} (h : LeavesAt d (off a (leavesBytes * t)) b l) : ∀ i < 12, WordAt d (a + BitVec.ofNat 64 (96 * t + 8 * i)) 8 (field b l i) := by
  obtain ⟨⟨⟨⟨_, -, v1, v2, -⟩, -⟩, v0⟩, ⟨⟨⟨_, -, f1, f2, -⟩, -⟩, f0⟩, ⟨⟨⟨_, -, s1, s2, -⟩, -⟩, s0⟩, ⟨_, -, o1, o2, -⟩, o0, -⟩ := h
  have w : ∀ {x n c : Nat} {y : BitVec 64}, y = off a x → x = c → UsizeAt d y n → WordAt d (a + BitVec.ofNat 64 c) 8 n := fun e1 e2 h ↦ by subst e1 e2; exact wordAt_of_usizeAt h
  have o2' : ∀ (x y : Nat) (p : BitVec 64), off (off p x) y = off p (x + y) := fun x y p ↦ by rw [off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
  intro i hi
  interval_cases i
  exacts [w rfl rfl v0, w (o2' _ _ _) rfl v1, w (o2' _ _ _) rfl v2, w (o2' _ _ _) rfl f0, w ((congrArg (off · 8) (o2' _ _ _)).trans (o2' _ _ _)) rfl f1, w ((congrArg (off · 16) (o2' _ _ _)).trans (o2' _ _ _)) rfl f2,
    w (o2' _ _ _) rfl s0, w ((congrArg (off · 8) (o2' _ _ _)).trans (o2' _ _ _)) rfl s1, w ((congrArg (off · 16) (o2' _ _ _)).trans (o2' _ _ _)) rfl s2, w (o2' _ _ _) rfl o0,
    w ((congrArg (off · 8) (o2' _ _ _)).trans (o2' _ _ _)) rfl o1, w ((congrArg (off · 16) (o2' _ _ _)).trans (o2' _ _ _)) rfl o2]

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 h0 : MachineData} {k : Nat} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat}
  {own hold : List (BitVec 64 × Nat)} {B : Bufs} {R : MachineState → Prop}

local notation "Cx'" => Cx rt S Sr σ T pool wp tb cell sc g m0 k
local notation "Kept'" => KeptAt rt S σ T pool wp tb cell sc (depth m0) (taken g) (g.regions m0) m0 σ' lines own
local notation "Hold'" => Hold rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0

/-- **A constant of the function** is in place, and none of the stack. -/
theorem tab_seen (X : Cx') {m : MachineData} (hk : Kept' m) {c : Label × List UInt8} (hc : c ∈ productsRodata) {n : Nat} (hn : c.2.length = n) (h0 : 0 < n) :
    Seen S m0 m.dmem ((Kraken.Labels.label! c.1).toBitVec, n) ∧ (Kraken.Labels.label! c.1).toBitVec.toNat % tableAlign c.1 = 0 ∧
      ∀ (o w : Nat) (v : BitVec 64), (∀ i < w, c.2[o + i]? = some (Sym.byteOf v i)) → ByteWord m.dmem ((Kraken.Labels.label! c.1).toBitVec + BitVec.ofNat 64 o) w v := by
  subst hn
  have hmem : ((Kraken.Labels.label! c.1).toBitVec, c.2.length) ∈ readOnly := List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
  have hnow := fun q (hq : InRange (Kraken.Labels.label! c.1).toBitVec c.2.length q) ↦ X.ro.now X.home hk ⟨_, hmem, hq⟩
  have htab := X.call.pre.2.2.2.2.2.2.2.2.2.1.1 c hc
  refine ⟨⟨h0, (X.ro.off _ hmem).1, fun i hi ↦ (hnow _ (inRange_lt' hi)).2.1, fun q hq ↦ (hnow q hq).2.2.2.2.2⟩, htab.1.2, fun o w v hw i hi ↦ ?_⟩
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp (hw i hi)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, (hnow _ (inRange_lt' hlt)).1]
  refine (htab.1.1 (o + i) hlt).trans ?_
  rw [he]

/-- **A refused allocation**: the walk from the call's return to `handle_error`. -/
theorem refusedAt {A : Cut2} {gs : Nat → BitVec 64} {w : Want} {ret : Nat} {c st1 st2 st' : MachineState} {own' : List (BitVec 64 × Nat)} {σ'' : RtState} (G : Got rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 σ'' lines own' A gs k st1.data w st')
    (h1 : w.stop = some (.call errL ret)) (h2 : w.dead = false) (h3 : (Reg64.rdi, Sym.lit 8) ∈ w.regs) {kp : List (BitVec 64 × Nat)} (ha : After m0 (Kit.written g m0) s0 c "malloc" [] kp st2) {i : Nat} (hi : retOf c.data = Host.addrOf (k + (i + 1)))
    (hx : reg st2.data .rax = 0) (href : Host.refuses) (hr : Reaches st2 st') (hcl : (calls.any fun c ↦ c == (i, some "malloc@GOTPCREL")) = true) : ProductsRefused k s0 st' := by
  have e1 := (G.stop _ h1).1
  have e2 := mem_of_allOf (G.live h2).2.2.2.1 h3
  refine lib_stop (i := i) hcl rfl ?_ (.inl ⟨e1, by rw [e2]; show BitVec.ofNat 64 8 ≠ 0; decide, href⟩)
  rw [← hi]
  exact ha.answered _ hx _ hr

/-- The address of a region as a template has it. -/
theorem ptr0 {A : Cut2} {gs : Nat → BitVec 64} {rs : List (BitVec 64 × Nat)} (hrs : A.regions gs = frameReg m0 :: rs) {i : Nat} {r : BitVec 64 × Nat} (hi : rs[i]? = some r) {d : MachineData} : (Sym.ptr (i + 1) 0).eval (A.envAt k gs d) = r.1 := by
  show (A.envAt k gs d).base (i + 1) + BitVec.ofInt 64 0 = _
  rw [base_at hrs hi]
  exact BitVec.add_zero _

/-- A word of a region of a template. -/
theorem at_word {A : Cut2} {gs : Nat → BitVec 64} {rs : List (BitVec 64 × Nat)} (hrs : A.regions gs = frameReg m0 :: rs) {i : Nat} {r : BitVec 64 × Nat} (hi : rs[i]? = some r) {d : MachineData} {d' : DataMem} {o n : Nat} {v : Sym} {x : BitVec 64}
    (h : ByteWord d' (r.1 + BitVec.ofNat 64 o) n x) (hv : v.eval (A.envAt k gs d) = x) : ByteWord d' ((A.envAt k gs d).base (i + 1) + BitVec.ofNat 64 o) n (v.eval (A.envAt k gs d)) := by
  rw [base_at hrs hi, hv]
  exact h

/-- A word of the frame that is a region's address. -/
theorem at_ptr {A : Cut2} {gs : Nat → BitVec 64} {rs : List (BitVec 64 × Nat)} (hrs : A.regions gs = frameReg m0 :: rs) {i : Nat} {r : BitVec 64 × Nat} (hi : rs[i]? = some r) {d : MachineData} {d' : DataMem} {a : BitVec 64}
    (h : Runtime.WordAt d' a 8 r.1.toNat) : Runtime.WordAt d' a 8 ((Sym.ptr (i + 1) 0).eval (A.envAt k gs d)).toNat := by
  rw [ptr0 hrs hi]
  exact h

omit [Host] in
/-- A word that is a number. -/
theorem at_num {d : DataMem} {a : BitVec 64} {n : Nat} (h : Runtime.WordAt d a 8 n) : Runtime.WordAt d a 8 (BitVec.ofNat 64 n).toNat := by
  rw [nat64 (word_lt h)]
  exact h

/-- The function's constant `j`, with its bytes. -/
@[expose] def lcp (j : Nat) : Label × List UInt8 := productsRodata.getD j ("", [])

omit [Host] in
/-- The words of the four constants. -/
theorem fill_consts : ∀ x ∈ [(0, 0, 0), (0, 8, 0), (0, 16, 8), (0, 24, 0), (1, 0, 8), (1, 8, 0), (1, 16, 0), (1, 24, 8), (2, 0, 0), (2, 8, 8), (3, 0, 0), (3, 8, 8), (3, 16, 0), (3, 24, 0)],
    ∀ i < 8, (lcp x.1).2[x.2.1 + i]? = some (Sym.byteOf (BitVec.ofNat 64 x.2.2) i) := by decide +kernel

omit [Host] in
theorem fill_cons : (∀ j < 4, lcp j ∈ productsRodata) ∧ (lcp 0).2.length = 32 ∧ (lcp 1).2.length = 32 ∧ (lcp 2).2.length = 16 ∧ (lcp 3).2.length = 32 ∧ tableAlign (lcp 0).1 = 32 ∧ tableAlign (lcp 1).1 = 32 ∧
    tableAlign (lcp 2).1 = 16 ∧ tableAlign (lcp 3).1 = 32 := by decide +kernel

omit [Host] in
theorem fill_names : (lcp 0).1 = ".LCPI384_0" ∧ (lcp 1).1 = ".LCPI384_1" ∧ (lcp 2).1 = ".LCPI384_2" ∧ (lcp 3).1 = ".LCPI384_3" := by decide +kernel

/-- A tree of positive depth stores two leaves or more in the first tree. -/
theorem two_le (X : Cx') : 2 ≤ (g.leaves 0).values.length := by
  by_contra h
  have h1 := X.pos
  rw [X.call.pre.2.2.2.2.2.2.2.1] at h1
  have : (g.leaves 0).values.length = 0 ∨ (g.leaves 0).values.length = 1 := by omega
  rcases this with h | h <;> rw [h] at h1 <;> revert h1 <;> decide

set_option maxHeartbeats 400000 in
/-- **The block for the `Vec` of levels is there** (310 to 342). -/
theorem to_asked (X : Cx') (u : Fin 3) (h : BuildHead rt S σ T pool wp tb cell sc g m0 u.val σ' lines B st.data) (hpc : st.pc = Host.addrOf (k + 310)) (hs : Reaches s0 st) (stop : ∀ st', ProductsRefused k s0 st' → R st')
    (cont : ∀ st' σ'' P, st'.pc = Host.addrOf (k + 342) → Hold' wrB ((g.bufs u).blocks ++ rest B g u) st.data.dmem lines (depth m0) ((P, 24 * (g.D + 1)) :: ((g.bufs u).blocks ++ rest B g u)) σ'' st'.data → Args g m0 u P st'.data → reg st'.data .r13 = BitVec.ofNat 64 (g.bufs u).sixteens.2 →
      Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have H := X.home
  have hD := X.call.small
  have hD0 := X.pos
  have hsy : "malloc" ∈ runtimeSyms := by decide
  have hk : KeptAt rt S σ T pool wp tb cell sc (depth m0) (taken g) (g.regions m0) m0 σ' lines ((g.bufs u).blocks ++ rest B g u) st.data := ((kept_body H).mp h.kept).perm (blocksAt_split B g u).symm
  generalize hho : (g.bufs u).blocks ++ rest B g u = hold at hk cont
  have P0 : Hold' wrB hold st.data.dmem lines (depth m0) hold σ' st.data := Hold.start hk h.rbp fun _ h ↦ h
  have lw := leaf_words (h.left u le_rfl)
  have f12 : ∀ i < 12, field (g.bufs u) (g.leaves u) i < 2 ^ 64 := fun i hi ↦ word_lt (lw i hi)
  have hrsi : (reg m0 .rsi, 288) ∈ Kit.written g m0 := List.mem_append_left _ (.tail _ (.head _))
  -- the head
  let vs : List (BitVec 64) := [reg m0 .rsi, gotAddr "malloc", BitVec.ofNat 64 (24 * (g.D + 1))] ++ (List.range 12).map fun i ↦ BitVec.ofNat 64 (field (g.bufs u) (g.leaves u) i)
  have hrs : (head u.val).regions (ghosts m0 vs) = frameReg m0 :: [(reg m0 .rsi, 288), (gotAddr "malloc", 8)] := rfl
  have g12 : ∀ i < 12, ghosts m0 vs (21 + i) = BitVec.ofNat 64 (field (g.bufs u) (g.leaves u) i) := fun i hi ↦ by interval_cases i <;> rfl
  refine P0.walk H X.placed (head_ok u.val u.isLt) (fs := [(32, .ptr 1 0), (608, .var 20)]) (ms := ((List.range 12).map fun i ↦ ⟨1, 96 * u.val + 8 * i, 8, .var (21 + i)⟩) ++ [⟨2, 0, 8, .label "malloc"⟩]) (c := (0, 0)) (bs := []) (bd := []) ⟨rfl, rfl, rfl, rfl⟩ hrs (fun r hr ↦ ?_) (List.pairwise_pair.mpr ?_) hpc ⟨h.rax, h.r15, trivial⟩ ⟨at_ptr (i := 0) hrs rfl h.leaves, at_num h.outerBytes, trivial⟩ (fun w hw ↦ ?_) ⟨?_, trivial⟩ trivial
    (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (.inl rfl) (fun w hw p hp ↦ by rw [List.mem_singleton.mp hw] at hp; cases hp) hs ⟨fun st1 G1 hs1 hlv1 ↦ ?_, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    exacts [rw_seen H hk hrsi (Nat.succ_pos 287), got_seen H hk hsy]
  · have := got_rw H hk hsy hrsi (Nat.succ_pos 287)
    unfold Apart at this ⊢
    exact this.symm
  · rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
      have hi := List.mem_range.mp hi
      exact at_word (i := 0) hrs rfl (.ofNat (lw i hi)) (g12 i hi)
    · rw [List.mem_singleton.mp hw]
      exact at_word (i := 1) hrs rfl (by rw [BitVec.add_zero]; exact got_label hk hsy) rfl
  · exact base_at (i := 1) hrs rfl
  obtain ⟨P1, -⟩ := hlv1 rfl
  obtain ⟨-, -, -, r1, w1, -⟩ := G1.live rfl
  have hst1 := G1.stop _ rfl
  refine P1.malloc H X.mal X.room hst1.1 (n := 24 * (g.D + 1)) (by rw [r1.1]; exact nat64 (by omega)) (by omega) hs1 fun st2 σ2 own2 hc P2 ha ↦ ?_
  have hpc2 : st2.pc = Host.addrOf (k + 339) := ha.pc.trans hst1.2
  have hrs2 : got.regions (ghosts m0 [0, 0, reg st2.data .rax, BitVec.ofNat 64 (24 * (g.D + 1))]) = frameReg m0 :: [] := rfl
  -- `malloc`'s answer
  refine P2.walk H X.placed got_ok (fs := [(608, .var 21)]) (c := (0, 0)) (bs := []) (bd := []) (ms := []) ⟨rfl, rfl, rfl, rfl⟩ hrs2 (fun _ h ↦ by cases h) .nil hpc2 ⟨rfl, trivial⟩ ⟨at_num (P2.frame.word (by decide) (by decide) h.outerBytes), trivial⟩ (fun _ h ↦ by cases h) trivial trivial
    (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (.inl rfl) (fun w hw p hp ↦ by simp only [wGot, List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> cases hp) (Reaches.refl _)
    ⟨fun st3 G3 hs3 _ ↦ .done _ (stop _ (refusedAt (i := 338) G3 rfl rfl (.head _) ha hst1.2 (of_decide_eq_true (and_self_zero _ G3.conds.1).symm) (cause_of_null hc (of_decide_eq_true (and_self_zero _ G3.conds.1).symm)) hs3 (by decide +kernel))), fun st3 G3 hs3 hlv3 ↦ ?_, trivial⟩
  have hne : reg st2.data .rax ≠ 0 := of_decide_eq_false (and_self_zero _ G3.conds.1).symm
  obtain ⟨-, hal, rfl⟩ := hc.resolve_left fun h ↦ hne h.1
  obtain ⟨P3, -⟩ := hlv3 rfl
  obtain ⟨-, f3, -, r3, w3, -⟩ := G3.live rfl
  obtain ⟨-, r1b, r115, r114, r113, -⟩ := r1
  obtain ⟨w352, w224, w96, w160, w40, w48, w56, w512, w80, -⟩ := w1
  obtain ⟨-, r3b, r313, r314, r315, -⟩ := r3
  have cs : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r := ha.regs
  have g1 : ∀ {o : Nat} (i : Nat), i < 12 → clear [(464, 472)] o = true → o + 8 ≤ 3072 → Runtime.WordAt st1.data.dmem (gf m0 o) 8 (ghosts m0 vs (21 + i)).toNat → FW m0 st3.data o (field (g.bufs u) (g.leaves u) i) :=
    fun i hi h2 h3 h4 ↦ f3.word h2 h3 (ha.frame.word rfl h3 (by rw [g12 i hi, nat64 (f12 i hi)] at h4; exact h4))
  refine cont st3 σ2 _ (G3.stop _ rfl) P3 ⟨r315.trans ((cs .r15 rfl).trans (r115.trans (g12 2 (by decide)))), r314.trans ((cs .r14 rfl).trans (r114.trans (g12 5 (by decide)))), r3b.trans ((cs .rbx rfl).trans r1b),
    g1 0 (by decide) rfl (by decide) w224, g1 1 (by decide) rfl (by decide) w96, g1 3 (by decide) rfl (by decide) w160, g1 4 (by decide) rfl (by decide) w40, g1 7 (by decide) rfl (by decide) w48, g1 8 (by decide) rfl (by decide) w56,
    g1 9 (by decide) rfl (by decide) w512, g1 10 (by decide) rfl (by decide) w80, w3.1, ?_, hal 3 (by decide) (by omega)⟩ (r313.trans ((cs .r13 rfl).trans (r113.trans (g12 6 (by decide))))) (ha.reach.trans hs3)
  have e : ((Sym.lit (96 * (u.val + 1))).eval ((head u.val).envAt k (ghosts m0 vs) st.data)).toNat = 96 * (u.val + 1) := nat64 (by omega)
  exact f3.word rfl (by decide) (ha.frame.word rfl (by decide) (e ▸ w352))

set_option maxHeartbeats 400000 in
/-- **Its levels are empty** (342 to 510). -/
theorem to_empty (X : Cx') (u : Fin 3) {lines0 : Nat → BitVec 64 × Nat} {σ1 : RtState} (h : BuildHead rt S σ T pool wp tb cell sc g m0 u.val σ1 lines0 B h0) {P : BitVec 64} (hpc : st.pc = Host.addrOf (k + 342))
    (P3 : Hold' wrB hold h0.dmem lines (depth m0) ((P, 24 * (g.D + 1)) :: hold) σ' st.data) (F : Args g m0 u P st.data) (h13 : reg st.data .r13 = BitVec.ofNat 64 (g.bufs u).sixteens.2) (hs : Reaches s0 st)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 510) → Hold' wrB hold h0.dmem lines (depth m0) ((P, 24 * (g.D + 1)) :: hold) σ' st'.data → Lev g.D st'.data.dmem P (fun _ ↦ noBuf) (fun _ ↦ []) → Filled g m0 u P st'.data → Reaches s0 st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have H := X.home
  have hD := X.call.small
  have hD0 := X.pos
  have hnd := List.nodup_cons.mp (own_nodup P3.kept)
  have hpb : (P, 24 * (g.D + 1)) ∈ (P, 24 * (g.D + 1)) :: hold := List.mem_cons_self
  have fr : ∀ {o v : Nat}, clear wrB o = true → o + 8 ≤ 3072 → FW m0 h0 o v → FW m0 st.data o v := fun h1 h2 h3 ↦ P3.frame.word h1 h2 h3
  -- the constants
  obtain ⟨c0, l0, l1, l2, l3, a0, a1, a2, a3⟩ := fill_cons
  obtain ⟨n0, n1, n2, n3⟩ := fill_names
  obtain ⟨s0', t0, v0⟩ := tab_seen X P3.kept (c0 0 (by decide)) l0 (by decide)
  obtain ⟨s1', t1, v1⟩ := tab_seen X P3.kept (c0 1 (by decide)) l1 (by decide)
  obtain ⟨s2', t2, v2⟩ := tab_seen X P3.kept (c0 2 (by decide)) l2 (by decide)
  obtain ⟨s3', t3, v3⟩ := tab_seen X P3.kept (c0 3 (by decide)) l3 (by decide)
  have coff : ∀ j < 4, ∀ q, InRange (Kraken.Labels.label! (lcp j).1).toBitVec (lcp j).2.length q → InRegions readOnly q := fun j hj q hq ↦ ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨lcp j, c0 j hj, rfl⟩), hq⟩
  rw [a0] at t0; rw [a1] at t1; rw [a2] at t2; rw [a3] at t3
  let L : Nat → BitVec 64 := fun j ↦ (Kraken.Labels.label! (lcp j).1).toBitVec
  let ws : List (BitVec 64) := [P, L 0, L 1, L 2, L 3, BitVec.ofNat 64 (g.leaves 0).values.length]
  have hrs3 : (fill g.D).regions (ghosts m0 ws) = frameReg m0 :: [(P, 24 * (g.D + 1)), (L 0, 32), (L 1, 32), (L 2, 16), (L 3, 32)] := rfl
  have hr3 : ∀ r ∈ [(P, 24 * (g.D + 1)), (L 0, 32), (L 1, 32), (L 2, 16), (L 3, 32)], Seen S m0 st.data.dmem r := fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    exacts [own_seen H P3.kept hpb, s0', s1', s2', s3']
  have pc : ∀ j < 4, ∀ n, (lcp j).2.length = n → Apart P (24 * (g.D + 1)) (L j) n ∨ n = 0 := fun j hj n hn ↦ by
    by_cases h0 : n = 0
    · exact .inr h0
    · exact .inl (Fragment.apart_of_disjoint (own_seen H P3.kept hpb).pos (by omega) (own_seen H P3.kept hpb).noWrap (X.ro.off _ (List.mem_append_right _ (List.mem_map.mpr ⟨lcp j, c0 j hj, by rw [hn]⟩))).1 fun q h1 h2 ↦
        ro_own P3.kept X.ro hpb (coff j hj q (by rw [hn]; exact h2)) h1)
  have hwf := ro_wf (k := k) H P3.kept hrs3 hr3 fun i j hi hj ↦ by
    have hj : j < 5 := hj
    by_cases h0 : i = 0
    · subst h0
      right
      interval_cases j
      exacts [(pc 0 (by decide) 32 l0).resolve_right (by decide), (pc 1 (by decide) 32 l1).resolve_right (by decide), (pc 2 (by decide) 16 l2).resolve_right (by decide), (pc 3 (by decide) 32 l3).resolve_right (by decide)]
    · left
      show i + 1 ∈ [2, 3, 4, 5] ∧ j + 1 ∈ [2, 3, 4, 5]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
  have len0 : (g.leaves 0).values.length < 2 ^ 64 := word_lt h.stored
  have hdn : (-BitVec.ofNat 64 (4 * (g.D / 4))).toNat = (BitVec.ofNat 64 (2 ^ 64 - 4 * (g.D / 4))).toNat := by
    rw [BitVec.toNat_neg, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have f288 : Runtime.WordAt st.data.dmem (gf m0 288) 8 (BitVec.ofNat 64 (2 ^ 64 - 4 * (g.D / 4))).toNat := hdn ▸ fr rfl (Nat.le_of_ble_eq_true rfl) h.depthNeg
  have b0 : ((fill g.D).envAt k (ghosts m0 ws) st.data).base 2 = L 0 := base_at (i := 1) hrs3 rfl
  have b1 : ((fill g.D).envAt k (ghosts m0 ws) st.data).base 3 = L 1 := base_at (i := 2) hrs3 rfl
  have b2 : ((fill g.D).envAt k (ghosts m0 ws) st.data).base 4 = L 2 := base_at (i := 3) hrs3 rfl
  have b3 : ((fill g.D).envAt k (ghosts m0 ws) st.data).base 5 = L 3 := base_at (i := 4) hrs3 rfl
  have cw := fun j o v (hx : (j, o, v) ∈ _) ↦ fill_consts (j, o, v) hx
  refine P3.walk_wf H X.placed (fill_ok hD0 (by omega)) (c := (P, 24 * (g.D + 1))) (bs := []) (bd := [alignFact 2 32, alignFact 3 32, alignFact 4 16, alignFact 5 32]) (xs := []) (fs := [(464, .ptr 1 0), (328, .var 23), (120, .lit g.D), (600, .lit (g.D &&& 112)), (280, .lit (g.D &&& 124)), (288, .lit (2 ^ 64 - 4 * (g.D / 4))), (576, .lit (3 * g.D)), (2208, .lit (g.D + 1))]) (ms := [⟨2, 0, 8, .lit 0⟩, ⟨2, 8, 8, .lit 0⟩, ⟨2, 16, 8, .lit 8⟩, ⟨2, 24, 8, .lit 0⟩, ⟨3, 0, 8, .lit 8⟩, ⟨3, 8, 8, .lit 0⟩, ⟨3, 16, 8, .lit 0⟩, ⟨3, 24, 8, .lit 8⟩, ⟨4, 0, 8, .lit 0⟩, ⟨4, 8, 8, .lit 8⟩, ⟨5, 0, 8, .lit 0⟩, ⟨5, 8, 8, .lit 8⟩, ⟨5, 16, 8, .lit 0⟩, ⟨5, 24, 8, .lit 0⟩]) ⟨rfl, rfl, rfl, rfl⟩ hrs3 hwf hpc trivial
    ⟨at_ptr (i := 0) hrs3 rfl F.w464, at_num (fr rfl (Nat.le_of_ble_eq_true rfl) h.stored), at_num (fr rfl (Nat.le_of_ble_eq_true rfl) h.fixed.depth), at_num (fr rfl (Nat.le_of_ble_eq_true rfl) h.depth112),
      at_num (fr rfl (Nat.le_of_ble_eq_true rfl) h.depth124), f288, at_num (fr rfl (Nat.le_of_ble_eq_true rfl) h.depth3),
      at_num (fr rfl (Nat.le_of_ble_eq_true rfl) h.outerLen), trivial⟩ (fun w hw ↦ ?_) ⟨b0.trans (by rw [← n0]), b1.trans (by rw [← n1]), b2.trans (by rw [← n2]), b3.trans (by rw [← n3]), trivial⟩ trivial (fun _ h ↦ by cases h) (fun p hp ↦ ?_)
    (.inr ⟨hpb, hnd.1⟩) (fun w hw p hp b n hb q hq ↦ ?_) hs ⟨fun st4 G4 hs4 _ ↦ ?_, fun st4 G4 hs4 hlv4 ↦ ?_, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [at_word (i := 1) hrs3 rfl (v0 0 8 _ (cw 0 0 0 (by decide))) rfl, at_word (i := 1) hrs3 rfl (v0 8 8 _ (cw 0 8 0 (by decide))) rfl, at_word (i := 1) hrs3 rfl (v0 16 8 _ (cw 0 16 8 (by decide))) rfl, at_word (i := 1) hrs3 rfl (v0 24 8 _ (cw 0 24 0 (by decide))) rfl, at_word (i := 2) hrs3 rfl (v1 0 8 _ (cw 1 0 8 (by decide))) rfl, at_word (i := 2) hrs3 rfl (v1 8 8 _ (cw 1 8 0 (by decide))) rfl,
      at_word (i := 2) hrs3 rfl (v1 16 8 _ (cw 1 16 0 (by decide))) rfl, at_word (i := 2) hrs3 rfl (v1 24 8 _ (cw 1 24 8 (by decide))) rfl, at_word (i := 3) hrs3 rfl (v2 0 8 _ (cw 2 0 0 (by decide))) rfl, at_word (i := 3) hrs3 rfl (v2 8 8 _ (cw 2 8 8 (by decide))) rfl, at_word (i := 4) hrs3 rfl (v3 0 8 _ (cw 3 0 0 (by decide))) rfl, at_word (i := 4) hrs3 rfl (v3 8 8 _ (cw 3 8 8 (by decide))) rfl,
      at_word (i := 4) hrs3 rfl (v3 16 8 _ (cw 3 16 0 (by decide))) rfl, at_word (i := 4) hrs3 rfl (v3 24 8 _ (cw 3 24 0 (by decide))) rfl]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    exacts [align_ok b0 (.inl ⟨t0, rfl⟩), align_ok b1 (.inl ⟨t1, rfl⟩), align_ok b2 (.inr ⟨t2, rfl⟩), align_ok b3 (.inl ⟨t3, rfl⟩)]
  · simp only [wFill, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · cases hp
    · rw [List.mem_singleton.mp hp, hrs3] at hb
      cases hb
      exact hq
  · have := cmp_ult len0 (by decide) G4.conds.1
    have h2 := two_le X
    simp at this
    omega
  obtain ⟨P4, -⟩ := hlv4 rfl
  obtain ⟨-, f4, -, r4, w4, z4⟩ := G4.live rfl
  have e13 : reg st4.data .r13 = P := r4.1.trans (ptr0 (i := 0) hrs3 rfl)
  have keep : ∀ {o v : Nat}, clear [(1472, 1496)] o = true → o + 8 ≤ 3072 → FW m0 st.data o v → FW m0 st4.data o v := fun h1 h2 h3 ↦ f4.word h1 h2 h3
  refine cont st4 (G4.stop _ rfl) P4 (Lev.empty fun i hi ↦ ?_) ?_ hs4
  · have hz : ∀ o v, (1, o, Sym.lit v) ∈ (List.range (g.D + 1)).flatMap (fun i ↦ [(1, 24 * i, Sym.lit 0), (1, 24 * i + 8, .lit 8), (1, 24 * i + 16, .lit 0)]) → v < 2 ^ 64 → Runtime.WordAt st4.data.dmem (P + BitVec.ofNat 64 o) 8 v := fun o v hm hv ↦ by
      have := mem_of_allOf z4 hm P (24 * (g.D + 1)) (by rw [hrs3]; rfl)
      rw [show (Sym.lit v).eval _ = BitVec.ofNat 64 v from rfl, nat64 hv] at this
      exact this
    have hm : ∀ x ∈ [(1, 24 * i, Sym.lit 0), (1, 24 * i + 8, .lit 8), (1, 24 * i + 16, .lit 0)], x ∈ (List.range (g.D + 1)).flatMap (fun i ↦ [(1, 24 * i, Sym.lit 0), (1, 24 * i + 8, .lit 8), (1, 24 * i + 16, .lit 0)]) :=
      fun x hx ↦ List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega), hx⟩
    exact ⟨hz _ _ (hm _ (.head _)) (by decide), hz _ _ (hm _ (.tail _ (.head _))) (by decide), hz _ _ (hm _ (.tail _ (.tail _ (.head _)))) (by decide)⟩
  obtain ⟨-, r412, -, r4b, r414, r415, -⟩ := r4
  have e1 : ((Sym.lit (g.D + 1)).eval ((fill g.D).envAt k (ghosts m0 ws) st.data)).toNat = g.D + 1 := nat64 (by omega)
  obtain ⟨w1, w2, w3', -⟩ := w4
  rw [ptr0 hrs3 rfl] at w2
  exact ⟨⟨r415.trans F.r15, r414.trans F.r14, r4b.trans F.rbx, keep rfl (by decide) F.w224, keep rfl (by decide) F.w96, keep rfl (by decide) F.w160, keep rfl (by decide) F.w40, keep rfl (by decide) F.w48, keep rfl (by decide) F.w56,
    keep rfl (by decide) F.w512, keep rfl (by decide) F.w80, keep rfl (by decide) F.w464, keep rfl (by decide) F.w352, F.al⟩, e13, r412.trans h13, e1 ▸ w1, w2, e1 ▸ w3'⟩

end

end

end ProverAsm.Bus.X64.Products.Build

#guard_axioms ProverAsm.Bus.X64.Products.Build.to_asked
#guard_axioms ProverAsm.Bus.X64.Products.Build.to_empty
