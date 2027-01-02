module

public import ProverAsm.Bus.X64.Balance.Trees.Leaf
public import ProverAsm.Bus.X64.Balance.Trees.T1Cuts
import all ProverAsm.Bus.X64.Balance.Trees.T1Cuts
import ProverAsm.Heavy

/-!
# A side's head (x86-64)

From 3089 the nine `Vec`s go to the iterators (`trees_start`). At the head of side `l` (3147) the code loads the side's three `Vec`s, and comes to the scan of the `LeafBlock`s (3186), or to the side's end (3130) if there is no block (`head_step`).
At the end `AtEnd` the registers have the three `Vec`s and the ranges.
-/

namespace ProverAsm.Bus.X64.Balance.Trees

open LeanVM.Parameters LeanVM.Prover
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64.Balance.CutState ProverAsm.Bus.X64.Balance.Leaves ProverAsm.Bus.X64.Balance.Serial ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Model.Bus.Stages (BusState)
open LeanVM.Protocol.Compile (Sponge)
open ProverAsm.Contract.Bus.Callees (SlotsAt)
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

set_option Elab.async false

@[expose] public section

/-- The address of the first iterator. -/
abbrev itr (c : Call) : BitVec 64 := rspOf c.m0 - BitVec.ofNat 64 2464 + BitVec.ofInt 64 296

/-- **At the head of side `l`**, or after the last side. -/
def AtHd [Host] (k : Nat) (c : Call) (F : Fix) (B : Blk) (V : Lev) (G : Grp) (ts : BitVec 64 × Nat) (s : BusState) (sp : Sponge) (lines : Nat → BitVec 64 × Nat) (O : Nat → BitVec 64 × Nat) (l : Nat) (st : MachineState) : Prop :=
  (∃ σ', Tr c F B V G ts s sp O l [] σ' lines st.data) ∧
    (l < 3 ∧ st.pc = Host.addrOf (k + 3147) ∧ reg st.data .rdx = N l ∧ reg st.data .r10 = itr c ∧ reg st.data .rsi = N (88 * (lbsOf c.a s).length) ∨ l = 3 ∧ st.pc = Host.addrOf (k + 3359))

/-- The registers of side `l` in the scan for its first range. -/
def scanR (c : Call) (V : Lev) (s : BusState) (l : Nat) : List (Reg64 × BitVec 64) :=
  [(.r8, N (capT c s 0 l)), (.rdi, V 0 l), (.r9, N (capT c s 1 l)), (.rbx, V 1 l), (.r11, N (capT c s 2 l)), (.r12, N (3 * l)), (.r10, itr c), (.rsi, N (88 * (lbsOf c.a s).length))]

/-- The words of side `l` that the head saves. -/
def scanW (c : Call) (V : Lev) (s : BusState) (l : Nat) : List (Nat × Nat) := [(8, (V 2 l).toNat), (104, l + 1), (608, sizT c s 1 l), (192, sizT c s 2 l), (160, sizT c s 0 l)]

/-- **In the scan for the first range**: the first `j` blocks have none for side `l`. -/
def AtNone [Host] (k : Nat) (c : Call) (F : Fix) (B : Blk) (V : Lev) (G : Grp) (ts : BitVec 64 × Nat) (s : BusState) (sp : Sponge) (lines : Nat → BitVec 64 × Nat) (O : Nat → BitVec 64 × Nat) (l j : Nat) (st : MachineState) : Prop :=
  (∃ σ', Tr c F B V G ts s sp O l [] σ' lines st.data) ∧ st.pc = Host.addrOf (k + 3186) ∧ j < (lbsOf c.a s).length ∧ acc c.a s l j = [] ∧ AllOf (fun p : Reg64 × BitVec 64 ↦ reg st.data p.1 = p.2) (scanR c V s l) ∧
    AllOf (fun p : Nat × Nat ↦ FW c st.data p.1 p.2) ((16, 8) :: scanW c V s l) ∧ reg st.data .rbp = N l ∧ reg st.data .r14 = off B.buf.1 (88 * j) ∧ reg st.data .rax = N (88 * ((lbsOf c.a s).length - j))

/-- **At the end of side `l`**, with its ranges in the buffer `b`. -/
def AtEnd [Host] (k : Nat) (c : Call) (F : Fix) (B : Blk) (V : Lev) (G : Grp) (ts : BitVec 64 × Nat) (s : BusState) (sp : Sponge) (lines : Nat → BitVec 64 × Nat) (O : Nat → BitVec 64 × Nat) (l : Nat) (b : BitVec 64 × Nat) (st : MachineState) : Prop :=
  (∃ σ', Tr c F B V G ts s sp O l (vb 16 b) σ' lines st.data) ∧ st.pc = Host.addrOf (k + 3130) ∧ (onesM c.a s l).length ≤ b.2 ∧ b.2 < 2 ^ 63 ∧ PtrOk b.1 ∧ RangesAt st.data.dmem b.1 (onesM c.a s l) ∧
    AllOf (fun p : Reg64 × BitVec 64 ↦ reg st.data p.1 = p.2) (scanR c V s l ++
      [(.r13, N (sizT c s 0 l)), (.r15, N (sizT c s 1 l)), (.rcx, V 2 l), (.rax, N (sizT c s 2 l)), (.rdx, N (l + 1)), (.r14, N b.2)]) ∧ reg st.data .rbp = N (onesM c.a s l).length ∧ FW c st.data 16 b.1.toNat

/-! ## The walks' facts -/

def W0 : Prop := ∃ S0, run code jtT [3147] q0.i q0.S = some [⟨[], S0, .at 3147⟩] ∧
  lfOk [] 0 q0 8 [(0, 280, 584)] [(.rdx, .lit 0), (.r10, .ptr 0 296), (.rsi, va 27)]
    (((List.range 3).flatMap fun k ↦ (List.range 3).flatMap fun i ↦ (List.range 3).map fun j ↦ (itOff k + 24 * i + 8 * j, va (9 * k + 3 * i + j))) ++ [(280, .lit 3), (368, .lit 3), (472, .lit 3)]) S0 = true

/-- The test of a capacity against the niche of `None`. -/
def cNone (i : Nat) : SBool := .cmp .eq .W64 (va i) (.lit 18446744073709551615)
def cNo : SBool := .cmp .eq .W64 (va 10) (.lit 0)

/-- The registers that the head loads. -/
def headR (l : Nat) : List (Reg64 × Sym) := [(.r8, va 1), (.rdi, va 2), (.r9, va 4), (.rbx, va 5), (.r11, va 7), (.r12, .lit (3 * l)), (.r10, .ptr 0 296), (.rsi, va 0)]

def W1 (l : Nat) : Prop := ∃ S0 S1 S2 S3 S4, run code jtT [3130, 3186, 4450, 4456, 4465] (q1 l).i (q1 l).S = some [⟨[(cNone 1, true)], S0, .at 4450⟩, ⟨[(cNone 4, true), (cNone 1, false)], S1, .at 4456⟩,
    ⟨[(cNone 7, true), (cNone 4, false), (cNone 1, false)], S2, .at 4465⟩, ⟨[(cNo, true), (cNone 7, false), (cNone 4, false), (cNone 1, false)], S3, .at 3130⟩, ⟨[(cNo, false), (cNone 7, false), (cNone 4, false), (cNone 1, false)], S4, .at 3186⟩] ∧
  lfOk [] 0 (q1 l) 8 [(0, 24, 32)] (headR l ++ [(.r13, va 3), (.r15, va 6), (.rcx, va 8), (.rax, va 9), (.rdx, .lit (l + 1)), (.r14, .lit 0), (.rbp, .lit 0)]) [(16, .lit 8)] S3 = true ∧
  lfOk [] 0 (q1 l) 8 [(0, 16, 32), (0, 112, 120), (0, 616, 624), (0, 200, 208), (0, 168, 176)] (headR l ++ [(.rbp, .lit l), (.r14, va 11), (.rax, va 0)]) [(16, .lit 8), (8, va 8), (104, .lit (l + 1)), (608, va 6), (192, va 9), (160, va 3)] S4 = true

end

public section

theorem w0_ok : W0 := ⟨_, y0, by decide +kernel⟩

theorem w1_ok : ∀ l < 3, W1 l
  | 0, _ => ⟨_, _, _, _, _, y1_0, by decide +kernel, by decide +kernel⟩
  | 1, _ => ⟨_, _, _, _, _, y1_1, by decide +kernel, by decide +kernel⟩
  | 2, _ => ⟨_, _, _, _, _, y1_2, by decide +kernel, by decide +kernel⟩

section
variable [Host] {c : Call} {F : Fix} {B : Blk} {V : Lev} {G : Grp} {ts : BitVec 64 × Nat} {s : BusState} {sp : Sponge} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {O : Nat → BitVec 64 × Nat} {s0 st : MachineState} {k l j : Nat}

theorem vec3_in {E : Env} {o i a b d : Nat} (hb : E.base 0 = rspOf c.m0 - BitVec.ofNat 64 2464) {m : MachineData} (h1 : FW c m o a) (h2 : FW c m (o + 8) b) (h3 : FW c m (o + 16) d) (e1 : ((va i).eval E).toNat = a) (e2 : ((va (i + 1)).eval E).toNat = b)
    (e3 : ((va (i + 2)).eval E).toNat = d) : ∀ x ∈ vec3 o i, x.n = 8 ∧ WordAt m.dmem (E.base x.r + BitVec.ofNat 64 x.off) 8 (x.v.eval E).toNat := fun x hx ↦ by
  simp only [vec3, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨rfl, by rw [hb]; exact fw_in h1 e1⟩
  · exact ⟨rfl, by rw [hb]; exact fw_in h2 e2⟩
  · exact ⟨rfl, by rw [hb]; exact fw_in h3 e3⟩

omit [Host] in
theorem ownT_zero (X : List (BitVec 64 × Nat)) : blT c B V G ts s O 0 ++ X = B.blocks c.a s ++ levBlocks V (levels2 c.a s) ++ G.blocks (groupsM c.a s) ++ vb 24 ts ++ X := by
  simp only [blT, List.range_zero, List.flatMap_nil, List.append_nil]

/-- **From the serial pass to the first side.** -/
theorem trees_start (hp : Placed code k) (hE : AtEntry c) (hS : 2464 ≤ c.S) (hpc : st.pc = Host.addrOf (k + 3089)) (h : AtLeaves c F B V G ts s sp σ' lines st.data) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtHd k c F B V G ts s sp lines O 0 st' ∧ Reaches s0 st') st := by
  have hbl : blT c B V G ts s O 0 ++ [] = B.blocks c.a s ++ levBlocks V (levels2 c.a s) ++ G.blocks (groupsM c.a s) ++ vb 24 ts := by rw [ownT_zero, List.append_nil]
  have b : Body c σ' lines (ownT c F B V G ts s O 0 ++ []) 0 st.data := by
    rw [← own_app, hbl]
    exact h.base.body
  have hcap : ∀ {k i : Nat}, k < 3 → i < 3 → capT c s k i < 2 ^ 60 ∧ sizT c s k i < 2 ^ 60 := fun {k i} hk hi ↦ by
    have h1 := (own_live b.call (List.mem_append_left _ (lev_ownT (F := F) (B := B) (V := V) (G := G) (ts := ts) (O := O) (l := 0) (c := c) (s := s) hk hi))).2.2.2.2.2
    have h2 := siz_capT (c := c) (s := s) (k := k) (l := i)
    simp only at h1
    omega
  obtain ⟨S0, hw, n0⟩ := w0_ok
  let vs : List (BitVec 64) := ((List.range 3).flatMap fun k ↦ (List.range 3).flatMap fun i ↦ [N (capT c s k i), V k i, N (sizT c s k i)]) ++ [N (88 * (lbsOf c.a s).length)]
  have hv : ∀ k < 3, ∀ i < 3, vs.getD (9 * k + 3 * i) 0 = N (capT c s k i) ∧ vs.getD (9 * k + 3 * i + 1) 0 = V k i ∧ vs.getD (9 * k + 3 * i + 2) 0 = N (sizT c s k i) := fun k hk i hi ↦ by
    interval_cases k <;> interval_cases i <;> exact ⟨rfl, rfl, rfl⟩
  have hlev : ∀ k < 3, ∀ i < 3, FW c st.data (levOff k + 24 * i) (capT c s k i) ∧ FW c st.data (levOff k + 24 * i + 8) (V k i).toNat ∧ FW c st.data (levOff k + 24 * i + 16) (sizT c s k i) := fun k hk i hi ↦ by
    obtain ⟨⟨⟨-, -, u1, u2, -⟩, u3⟩, -⟩ := h.levels k hk i hi
    rw [bf_off] at u1 u2
    exact ⟨ProverAsm.Bus.X64.wordAt_of_usizeAt u3, ProverAsm.Bus.X64.wordAt_of_usizeAt u1, ProverAsm.Bus.X64.wordAt_of_usizeAt u2⟩
  have hn : 88 * (lbsOf c.a s).length < 2 ^ 64 := by
    obtain ⟨hv, hw, -⟩ := h.blocks.blocks
    have := hv.le
    by_cases h0 : B.buf.2 = 0
    · omega
    · have h1 := (own_live b.call (List.mem_append_left _ (B_ownT (F := F) (V := V) (G := G) (ts := ts) (O := O) (l := 0) (x := (B.buf.1, 88 * B.buf.2)) (List.mem_append_right _ (List.mem_append_left _ (by rw [vb, ite_eq_right h0]; exact List.mem_singleton_self _)))))).2.2.2.2.2
      simp only at h1
      omega
  refine tm_walk hE b hS hp [] [] vs hw hpc rfl rfl (Nat.zero_le _) (fun _ h ↦ absurd h List.not_mem_nil) .nil (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) (fun x hx ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) ⟨trivial, trivial⟩ ⟨fun st1 hl1 hr1 hk1 ↦ .done _ ?_, trivial⟩
  · have V1 : ∀ {n i : Nat}, n < 3 → i < 3 → ∀ x ∈ vec3 (levOff n + 24 * i) (9 * n + 3 * i), x.n = 8 ∧ WordAt st.data.dmem (((q0.envAt k (gh c.m0 ([] ++ []) vs) st.data)).base x.r + BitVec.ofNat 64 x.off) 8 (x.v.eval (q0.envAt k (gh c.m0 ([] ++ []) vs) st.data)).toNat := fun {n i} hk hi ↦
      have ⟨a1, a2, a3⟩ := hlev n hk i hi
      have ⟨e1, e2, e3⟩ := hv n hk i hi
      have gv : ∀ j, (Sym.var (40 + j)).eval (q0.envAt k (gh c.m0 ([] ++ []) vs) st.data) = vs.getD j 0 := fun j ↦ by
        show gh c.m0 ([] ++ []) vs (40 + j) = _
        unfold gh
        rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
      vec3_in rfl a1 a2 a3 (by rw [gv, e1, ofNat_nat (by have := (hcap hk hi).1; omega)]) (by rw [gv, e2]) (by rw [gv, e3, ofNat_nat (by have := (hcap hk hi).2; omega)])
    simp only [List.mem_append] at hx
    rcases hx with ((((((((hx | hx) | hx) | hx) | hx) | hx) | hx) | hx) | hx) | hx
    · exact V1 (n := 0) (i := 0) (by decide) (by decide) x hx
    · exact V1 (n := 0) (i := 1) (by decide) (by decide) x hx
    · exact V1 (n := 0) (i := 2) (by decide) (by decide) x hx
    · exact V1 (n := 1) (i := 0) (by decide) (by decide) x hx
    · exact V1 (n := 1) (i := 1) (by decide) (by decide) x hx
    · exact V1 (n := 1) (i := 2) (by decide) (by decide) x hx
    · exact V1 (n := 2) (i := 0) (by decide) (by decide) x hx
    · exact V1 (n := 2) (i := 1) (by decide) (by decide) x hx
    · exact V1 (n := 2) (i := 2) (by decide) (by decide) x hx
    · obtain rfl := List.mem_singleton.mp hx
      exact ⟨rfl, fw_in h.bytes (ofNat_nat hn)⟩
  · obtain ⟨K, ⟨r1, r2, r3, -⟩, hws⟩ := lf_out hl1 hk1 n0
    have hst : Stay c [(272, 576)] (psRegion c :: (ownT c F B V G ts s O 0 ++ [])) st.data st1.data := K.stay0 hE b (fun y hy ↦ List.mem_cons.mp hy) rfl rfl
    have rd : ∀ {y}, y ∈ ownT c F B V G ts s O 0 → y ∈ psRegion c :: (ownT c F B V G ts s O 0 ++ []) := fun h ↦ List.mem_cons_of_mem _ (List.mem_append_left _ h)
    have hwd : ∀ n < 3, ∀ i < 3, ∀ j < 3, FW c st1.data (itOff n + 24 * i + 8 * j) (vs.getD (9 * n + 3 * i + j) 0).toNat := fun n hk i hi j hj ↦
      mem_of_allOf hws (a := (itOff n + 24 * i + 8 * j, va (9 * n + 3 * i + j))) (List.mem_append_left _ (List.mem_flatMap.mpr ⟨n, List.mem_range.mpr hk, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩⟩)) |> fun h ↦ by
        have gv : (Sym.var (40 + (9 * n + 3 * i + j))).eval (q0.envAt k (gh c.m0 ([] ++ []) vs) st.data) = vs.getD (9 * n + 3 * i + j) 0 := by
          show gh c.m0 ([] ++ []) vs (40 + (9 * n + 3 * i + j)) = _
          unfold gh
          rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
        rw [← gv]
        exact h
    have hb1 := K.body
    refine ⟨⟨⟨σ', ?_⟩, .inl ⟨by decide, hl1.2.2, r1, r2, r3⟩⟩, hr.trans hr1⟩
    refine ⟨?_, blocksOk_keep hE b hb1 h.blocks hst rfl fun y hy ↦ rd (B_ownT hy), groupsOk_keep h.groups hst rfl fun y hy ↦ rd (G_ownT hy), tasksOk_keep h.tasks hst rfl fun y hy ↦ rd (ts_ownT hy),
      hst.fw h.nBlocks (by decide) (by omega), hst.fw h.stop (by decide) (by omega), hst.fw h.bytes (by decide) (by omega), hst.fw h.first (by decide) (by omega), fun k hk i hi ↦ ?_, fun k hk i hi ↦ ?_, fun k hk i hi ↦ ?_, fun i hi ↦ absurd hi (Nat.not_lt_zero _),
      fun i hi ↦ absurd hi (Nat.not_lt_zero _), ⟨mem_of_allOf hws (a := (280, .lit 3)) (List.mem_append_right _ (by simp)), mem_of_allOf hws (a := (368, .lit 3)) (List.mem_append_right _ (by simp)), mem_of_allOf hws (a := (472, .lit 3)) (List.mem_append_right _ (by simp))⟩⟩
    · exact base_keep hE h.base (by rw [own_app]; exact hb1) hst (by decide) List.mem_cons_self fun y hy ↦ rd (heap_ownT hy)
    · obtain ⟨e1, e2, e3⟩ := hv k hk i hi
      have w0 := hwd k hk i hi 0 (by decide)
      have w1 := hwd k hk i hi 1 (by decide)
      have w2 := hwd k hk i hi 2 (by decide)
      rw [Nat.add_zero, Nat.add_zero, e1, ofNat_nat (by have := (hcap hk hi).1; omega)] at w0
      rw [e2] at w1
      rw [e3, ofNat_nat (by have := (hcap hk hi).2; omega)] at w2
      exact ⟨w0, w1, w2⟩
    · exact slotsAt_keep (h.levels k hk i hi).2 (hst.held (.inr ⟨_, rd (lev_ownT hk hi), rfl, Nat.mul_le_mul_left _ siz_capT⟩))
    · obtain ⟨⟨⟨-, -, -, -, -, -, g⟩, -⟩, -⟩ := h.levels k hk i hi
      exact g

omit [Host] in
theorem none_dec {x : Nat} (hx : x < 2 ^ 60) (h : CmpOp.eq.apply .W64 (N x) (BitVec.ofNat 64 18446744073709551615) = true) : False := by
  have h1 := congrArg BitVec.toNat (of_decide_eq_true (eq_dec h).symm)
  rw [ofNat_nat (by omega), BitVec.toNat_ofNat] at h1
  omega

/-- **The head of a side.** -/
theorem head_step (hp : Placed code k) (hE : AtEntry c) (hS : 2464 ≤ c.S) (h : AtHd k c F B V G ts s sp lines O l st) (hl : l < 3) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (AtNone k c F B V G ts s sp lines O l 0 st' ∨ AtEnd k c F B V G ts s sp lines O l (8, 0) st') ∧ Reaches s0 st') st := by
  obtain ⟨⟨σ', h⟩, ⟨-, hpc, h1, h2, h3⟩ | ⟨h0, -⟩⟩ := h
  swap
  · omega
  have b := h.body
  obtain ⟨S0, S1, S2, S3, S4, hw, n3, n4⟩ := w1_ok l hl
  obtain ⟨a1, a2, a3⟩ := h.iters 0 (by decide) l hl
  obtain ⟨a4, a5, a6⟩ := h.iters 1 (by decide) l hl
  obtain ⟨a7, a8, a9⟩ := h.iters 2 (by decide) l hl
  obtain ⟨c1, d1⟩ := h.cap_lt (k := 0) (by decide) hl
  obtain ⟨c2, d2⟩ := h.cap_lt (k := 1) (by decide) hl
  obtain ⟨c3, d3⟩ := h.cap_lt (k := 2) (by decide) hl
  obtain ⟨hnb, -, hbw, hbw'⟩ := h.buf
  have hn : (lbsOf c.a s).length < 2 ^ 60 := by
    by_cases h0 : 0 < (lbsOf c.a s).length
    · have := hbw' h0; omega
    · omega
  let vs : List (BitVec 64) := [N (88 * (lbsOf c.a s).length), N (capT c s 0 l), V 0 l, N (sizT c s 0 l), N (capT c s 1 l), V 1 l, N (sizT c s 1 l), N (capT c s 2 l), V 2 l, N (sizT c s 2 l), N (lbsOf c.a s).length, B.buf.1]
  have small : ∀ {L : List (Nat × Nat)} {m'}, FrSame c.m0 2456 (2456 + 8 + 64) L st.data.dmem m'.dmem → Stay c L [] st.data m' := fun h ↦ ⟨h, fun _ h ↦ absurd h List.not_mem_nil⟩
  refine tm_walk hE b hS hp [] [] vs hw hpc rfl rfl (Nat.zero_le _) (fun _ h ↦ absurd h List.not_mem_nil) .nil (fun _ h ↦ absurd h List.not_mem_nil) (fun p hp' ↦ ?_) (fun x hx ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st1 hl1 _ _ ↦ (none_dec c1 hl1.2.1.1).elim, fun st1 hl1 _ _ ↦ (none_dec c2 hl1.2.1.1).elim, fun st1 hl1 _ _ ↦ (none_dec c3 hl1.2.1.1).elim, fun st1 hl1 hr1 hk1 ↦ .done _ ⟨.inr ?_, hr.trans hr1⟩, fun st1 hl1 hr1 hk1 ↦ .done _ ⟨.inl ?_, hr.trans hr1⟩, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
  · simp only [List.mem_append] at hx
    rcases hx with ((hx | hx) | hx) | hx
    · exact vec3_in (E := (q1 l).envAt k (gh c.m0 ([] ++ []) vs) st.data) (i := 1) rfl a1 a2 a3 (show (N (capT c s 0 l)).toNat = _ from ofNat_nat (by omega)) rfl (show (N (sizT c s 0 l)).toNat = _ from ofNat_nat (by omega)) x hx
    · exact vec3_in (E := (q1 l).envAt k (gh c.m0 ([] ++ []) vs) st.data) (i := 4) rfl a4 a5 a6 (show (N (capT c s 1 l)).toNat = _ from ofNat_nat (by omega)) rfl (show (N (sizT c s 1 l)).toNat = _ from ofNat_nat (by omega)) x hx
    · exact vec3_in (E := (q1 l).envAt k (gh c.m0 ([] ++ []) vs) st.data) (i := 7) rfl a7 a8 a9 (show (N (capT c s 2 l)).toNat = _ from ofNat_nat (by omega)) rfl (show (N (sizT c s 2 l)).toNat = _ from ofNat_nat (by omega)) x hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨rfl, fw_in h.nBlocks (ofNat_nat (by omega))⟩
      · exact ⟨rfl, fw_in h.first rfl⟩
  · -- no block
    obtain ⟨K, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, -⟩, ⟨w1, -⟩⟩ := lf_out hl1 hk1 n3
    have hst : Stay c scanL (psRegion c :: (ownT c F B V G ts s O l ++ [])) st.data st1.data := K.stay0 hE b (fun y hy ↦ List.mem_cons.mp hy) rfl rfl
    have h0 := congrArg BitVec.toNat (of_decide_eq_true (eq_dec (show CmpOp.eq.apply .W64 (N (lbsOf c.a s).length) (BitVec.ofNat 64 0) = true from hl1.2.1.1)).symm)
    rw [ofNat_nat (by omega)] at h0
    have h0 : (lbsOf c.a s).length = 0 := h0
    have e0 : onesM c.a s l = [] := by rw [ones_eq, h0, acc_zero]; exact List.mergeSort_nil
    refine ⟨⟨σ', h.keep hE (by omega) K.body hst⟩, hl1.2.2, by rw [e0]; exact Nat.zero_le _, Nat.two_pow_pos _, by unfold PtrOk; decide, by rw [e0]; exact ⟨show (8 : BitVec 64).toNat + 16 * 0 ≤ 2 ^ 64 by decide, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, trivial⟩, ?_, w1⟩
    · rw [e0]; exact r15
  · obtain ⟨K, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, -⟩, ⟨w1, w2, w3, w4, w5, w6, -⟩⟩ := lf_out hl1 hk1 n4
    have hst : Stay c scanL (psRegion c :: (ownT c F B V G ts s O l ++ [])) st.data st1.data := K.stay0 hE b (fun y hy ↦ List.mem_cons.mp hy) rfl rfl
    have h0 := of_decide_eq_false (eq_dec (show CmpOp.eq.apply .W64 (N (lbsOf c.a s).length) (BitVec.ofNat 64 0) = false from hl1.2.1.1)).symm
    have h0 : 0 < (lbsOf c.a s).length := Nat.pos_of_ne_zero fun e ↦ h0 (by rw [e])
    refine ⟨⟨σ', h.keep hE (by omega) K.body hst⟩, hl1.2.2, h0, acc_zero, ⟨r1, r2, r3, r4, r5, r6, r7, r8, trivial⟩, ⟨w1, w2, ?_, ?_, ?_, ?_, trivial⟩, r9, by rw [Nat.mul_zero]; exact r10.trans (BitVec.add_zero _).symm, r11⟩
    · exact (ofNat_nat (show l + 1 < 2 ^ 64 by omega)) ▸ w3
    · exact (ofNat_nat (show sizT c s 1 l < 2 ^ 64 by omega)) ▸ w4
    · exact (ofNat_nat (show sizT c s 2 l < 2 ^ 64 by omega)) ▸ w5
    · exact (ofNat_nat (show sizT c s 0 l < 2 ^ 64 by omega)) ▸ w6

end

#guard_axioms trees_start
#guard_axioms head_step

end

end ProverAsm.Bus.X64.Balance.Trees
