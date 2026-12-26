module

public import ProverAsm.Runtime.X64.Worker.Frm
public meta import ProverAsm.Runtime.X64.Worker.Frm
public import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1Closure0
public meta import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1Closure0
public import Bridge.ProverX64V3Clmul.Code.Runtime.SpawnHooksDrop
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.SpawnHooksDrop
public import Bridge.ProverX64V3Clmul.Code.Runtime.DropHookSlice
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.DropHookSlice
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
import all Kraken.X64.Semantics

/-!
# The start's hooks: `__rust_begin_short_backtrace` of the child hooks' closure

The function (at `233458` of the pinned assembly) takes the list of hooks that the creator left in the closure, puts it
in the thread's `SPAWN_HOOKS`, drops the list that was there, and runs the closure's hooks. The pool's closure has no
hook and an empty list, and `SPAWN_HOOKS` is as the image holds it. So it registers the thread-local's destructor
(`register`), and leaves `SPAWN_HOOKS` with an empty list and state `0` (`hooks_run`).

Regions: `0` the frame, 112 bytes; `1` the closure's first 32 bytes, on the caller's stack; `2` `SPAWN_HOOKS`.
-/

namespace ProverAsm.Runtime.Worker.Hooks

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Runtime.Hrk
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff)

@[expose] public section

/-- The pushed registers. -/
def pushed : List (Nat × Reg64) := [(64, .rbx), (72, .r12), (80, .r13), (88, .r14), (96, .r15), (104, .rbp)]

/-- `SPAWN_HOOKS`, from the thread's block (`var 0`). -/
def cellSym : Sym := .bin .add .W64 (.var 0) (.label spawnHooksDtpoffLabel)

/-- The two addresses in it that the code computes. -/
def cellAt : List (Sym × Nat × Int) :=
  [(cellSym, 2, 0), (.bin .add .W64 (.var 0) (.bin .add .W64 (.label spawnHooksDtpoffLabel) (.lit 8)), 2, 8)]

def S0 : SState := cutS [120, 32, 16] [(.rsp, .ptr 0 112), (.rdi, .ptr 1 0)] [] [] [] [⟨1, 24, 8, .lit 0⟩]
def S14 : SState :=
  cutS [120, 32, 16] [(.rsp, .ptr 0 8), (.rax, .var 0), (.rbx, .ptr 1 0)] [] cellAt [] [⟨2, 8, 1, .lit 1⟩]
def S92 : SState :=
  cutS [120, 32, 16] [(.rsp, .ptr 0 8), (.r14, cellSym), (.rbx, .ptr 1 0), (.r15, .lit 0)] [] cellAt []
    [⟨2, 0, 8, .lit 0⟩]
def S24 : SState :=
  cutS [120, 32, 16] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)] [] [] []
    [⟨0, 16, 8, .lit 0⟩, ⟨1, 0, 8, .lit 0⟩, ⟨1, 16, 8, .lit 0⟩]
def S73 : SState := cutS [120, 32, 16] [(.rsp, .ptr 0 8), (.r12, .lit 0)] [] [] [] []

/-- `SpawnHooks::drop` of an empty list. -/
def dropS : SState := cutS [64, 8] [(.rsp, .ptr 0 56), (.rdi, .ptr 1 0)] [] [] [] [⟨1, 0, 8, .lit 0⟩]

/-- The drop glue of an empty slice. -/
def sliceS : SState := cutS [64] [(.rsp, .ptr 0 56), (.rsi, .lit 0)] [] [] [] []

/-- The function's ranges: the closure's first 32 bytes at `a`, and `SPAWN_HOOKS`. -/
def ranges [Kraken.Labels] (tb a : BitVec 64) : List (BitVec 64 × Nat) := [(a, 32), (spawnHooksCell tb, 16)]

/-- The words of the closure that are read after a call. -/
def cloW : List (Nat × Nat) := [(0, 8), (16, 8)]

/-- The words of `SPAWN_HOOKS`: the list, the state byte. -/
def cellW : List (Nat × Nat) := [(0, 8), (8, 1)]

end

set_option Elab.async false

section
open ProverX64V3Clmul.Pool.Closure0Closure1Closure0
sym_walk w0 := run code jumpTargets [] 0 S0
sym_walk w14 := run code jumpTargets [] 14 S14
sym_walk w92 := run code jumpTargets [] 92 S92
sym_walk w24 := run code jumpTargets [] 24 S24
sym_walk w73 := run code jumpTargets [] 73 S73
end

sym_walk wDrop := run ProverX64V3Clmul.Runtime.SpawnHooksDrop.code ProverX64V3Clmul.Runtime.SpawnHooksDrop.jumpTargets
  [] 0 dropS
sym_walk wSlice := run ProverX64V3Clmul.Runtime.DropHookSlice.code ProverX64V3Clmul.Runtime.DropHookSlice.jumpTargets
  [] 0 sliceS

public section

section
variable {X : Type} [Host] {rt : Runtime} {Pk : PthreadKeys} {H : Hand X} {I : OneThread X → OneThread X → Prop}
  {J : X → DataMem → Prop}
  {M0 M : BitVec 64 → Prop} {σ1 : RtState} {d1 : DataMem} {K : X → DataMem → Prop} {c : OneThread X}
  {n k kr kd ks : Nat} {tb a : BitVec 64} {Post : OneThread X → Prop} {m0 : MachineData}

/-- **`SpawnHooks::drop`** of the empty list at `a`: the list stays empty. -/
theorem drop_run (hs : Setting rt Pk H I M0) (hK : Stable H J K) (h : Ok rt Pk H I M0 σ1 d1 M K c)
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.SpawnHooksDrop.code kd) (hk : Stk M c.st.data (56 + n))
    (hpc : c.st.pc = Host.addrOf (kd + 0)) (hdi : reg c.st.data .rdi = a) (hnw : NoWrap a 8)
    (hown : ∀ i < 8, M (a + BitVec.ofNat 64 i))
    (hoff : ∀ i < 8, ¬ scratchRet c.st.data (56 + n) (a + BitVec.ofNat 64 i)) (hw : WordAt c.st.data.dmem a 8 0)
    (cont : ∀ c', Ok rt Pk H I M0 σ1 d1 M K c' → Done M (56 + n) [(a, 8)] c.st.data c'.st →
      WordAt c'.st.data.dmem a 8 0 → Runs rt Pk tb H I J Post c') : Runs rt Pk tb H I J Post c := by
  have hR : Ranges H M c.st.data (56 + n) [(a, 8)] [] := by
    refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_, List.pairwise_singleton _ _,
      fun _ h ↦ absurd h List.not_mem_nil, fun r hr ↦ ?_⟩ <;>
      obtain rfl := List.mem_singleton.mp hr
    · exact hown
    · exact hoff
    · exact ⟨hnw, Nat.succ_pos 7⟩
  have h0 : a + BitVec.ofNat 64 0 = a := BitVec.add_zero _
  have hw0 : WordAt c.st.data.dmem (a + BitVec.ofNat 64 0) 8 0 := by rw [h0]; exact hw
  refine h.leafFn hs hK hk hR (vars := fun _ ↦ 0) hp wDrop (by decide +kernel) (by decide +kernel) hpc
    (fun ret ↦ body_match rfl ⟨rfl, rfl, trivial⟩ ⟨frame_top.symm, hdi.trans (BitVec.add_zero _).symm, trivial⟩ trivial
      trivial ⟨hw0, trivial⟩ trivial) fun s c' ret hm hc' ha hd ↦ cont c' hc' hd ?_
  have := written hm ha (r := 1) (o := 0) (n := 8) (b := a) (sz := 8) rfl (by decide) (v := .lit 0) (by decide +kernel)
    (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide)) fun i hi ↦ by rw [Nat.zero_add]; exact hown i hi
  rw [h0] at this
  exact this

/-- **The drop glue of a slice with no hook.** -/
theorem slice_run (hs : Setting rt Pk H I M0) (hK : Stable H J K) (h : Ok rt Pk H I M0 σ1 d1 M K c)
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DropHookSlice.code ks) (hk : Stk M c.st.data (56 + n))
    (hpc : c.st.pc = Host.addrOf (ks + 0)) (hsi : reg c.st.data .rsi = 0#64)
    (cont : ∀ c', Ok rt Pk H I M0 σ1 d1 M K c' → Done M (56 + n) [] c.st.data c'.st → Runs rt Pk tb H I J Post c') :
    Runs rt Pk tb H I J Post c := by
  have hR : Ranges H M c.st.data (56 + n) [] [] := by
    refine ⟨?_, ?_, .nil, ?_, ?_⟩ <;> exact fun _ h ↦ absurd h List.not_mem_nil
  exact h.leafFn hs hK hk hR (vars := fun _ ↦ 0) hp wSlice (by decide +kernel) (by decide +kernel) hpc
    (fun ret ↦ body_match rfl ⟨rfl, trivial⟩ ⟨frame_top.symm, hsi, trivial⟩ trivial trivial trivial trivial)
    fun s c' ret _ hc' _ hd ↦ cont c' hc' hd

omit [Host] in
/-- `SPAWN_HOOKS`' address. -/
theorem cell_eval [Kraken.Labels] {env : Env} (h : env.vars 0 = tb) : cellSym.eval env = spawnHooksCell tb := by
  show (Sym.bin .add .W64 (.var 0) (.label spawnHooksDtpoffLabel)).eval env = _
  rw [add64]
  show env.vars 0 + _ = _
  rw [h]
  rfl

/-- The two addresses in `SPAWN_HOOKS`. -/
theorem cell_alias (m : MachineData) (ret : BitVec 64) :
    AllOf (fun p ↦ p.1.eval (bodyEnv m0 112 (ranges tb a) [] (fun _ ↦ tb) ret m) =
      (bodyEnv m0 112 (ranges tb a) [] (fun _ ↦ tb) ret m).base p.2.1 + BitVec.ofInt 64 p.2.2) cellAt := by
  refine ⟨(cell_eval (tb := tb) rfl).trans (BitVec.add_zero _).symm, ?_, trivial⟩
  show (Sym.bin .add .W64 (.var 0) (.bin .add .W64 (.label spawnHooksDtpoffLabel) (.lit 8))).eval _ =
    tb + addrOf spawnHooksDtpoffLabel + 8#64
  rw [add64, add64, BitVec.add_assoc]
  rfl

/-- **The body's state**, RSP at offset `o`: the frame, RBX the closure, its words `0`. -/
structure At (M : BitVec 64 → Prop) (T : Nat) (tb a : BitVec 64) (m0 : MachineData) (o : Nat) (m : MachineData) :
    Prop where
  frm : Frm M 112 (T + 56) (ranges tb a) pushed m0 o m
  rbx : reg m .rbx = a
  clo : Words m.dmem a cloW zeros

/-- A leaf of the body that keeps RBX and the closure. -/
@[expose] def atOk (S : SState) (o : Nat) : Bool :=
  writesOk S && bodyOk S pushed 112 o && S.reg .rbx == some (.ptr 1 0) &&
    cloW.all fun p ↦ decide (p.1 + p.2 ≤ 32) && misses S 1 p.1 p.2

variable (hs : Setting rt Pk H I M0) (hK : Stable H J K)
  (hp : NativeRustcX64.Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure0.code k)
  (hk : Stk M m0 (112 + (rt.budget + 56)))
  (hR : Ranges H M m0 (112 + (rt.budget + 56)) (ranges tb a) [])
include hs hK hp hk hR

omit hK hp in
theorem At.walk {o o' : Nat} (hA : At M rt.budget tb a m0 o c.st.data) (h : Ok rt Pk H I M0 σ1 d1 M K c)
    {S : SState} {ret : BitVec 64} {s : MachineState} {c' : OneThread X}
    (hm : Match (bodyEnv m0 112 (ranges tb a) [] (fun _ ↦ tb) ret c.st.data) S s.data) (ha : After M s c')
    (hv : Moved M (bodyEnv m0 112 (ranges tb a) [] (fun _ ↦ tb) ret c.st.data) S c c') (hS : atOk S o' = true) :
    At M rt.budget tb a m0 o' c'.st.data := by
  simp only [atOk, Bool.and_eq_true, beq_iff_eq] at hS
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hS
  exact ⟨hA.frm.walk hk h hs hR hm ha hv h1 h2, (ha.reg hm h3).trans (BitVec.add_zero _),
    hv.words hm (body_wf hs h hk hR) (r := 1) rfl h4 h1 (hR.own (a, 32) (by simp [ranges])) hA.clo⟩

omit hs hK hp in
/-- The frame after a call that wrote at most the frame's bytes below `lo ≤ 64`. -/
theorem frm_back (hF : Frm M 112 (rt.budget + 56) (ranges tb a) pushed m0 0 c.st.data) {S lo : Nat}
    {vs : List (BitVec 64 × Nat)} {c' : OneThread X} (hS : S ≤ rt.budget + 56) (hd : Done M S vs c.st.data c'.st)
    (hlo : lo ≤ 64)
    (hvs : ∀ q, InWords vs q → (frameOf m0 112).toNat ≤ q.toNat ∧ q.toNat < (frameOf m0 112).toNat + lo) :
    Frm M 112 (rt.budget + 56) (ranges tb a) pushed m0 8 c'.st.data := by
  refine hF.back hk hS hd (lo := lo) ?_ (by omega) (fun q hq ↦ .inr (hvs q hq)) fun i hi ↦ frame_ws hk hR hi
  simp only [saves, pushed, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

omit hs hK hp in
/-- The body's state after a call that wrote at most the frame's bytes below `lo ≤ 64`. -/
theorem At.back (hA : At M rt.budget tb a m0 0 c.st.data) {S lo : Nat} {vs : List (BitVec 64 × Nat)} {c' : OneThread X}
    (hS : S ≤ rt.budget + 56) (hd : Done M S vs c.st.data c'.st) (hlo : lo ≤ 64)
    (hvs : ∀ q, InWords vs q → (frameOf m0 112).toNat ≤ q.toNat ∧ q.toNat < (frameOf m0 112).toNat + lo) :
    At M rt.budget tb a m0 8 c'.st.data := by
  exact ⟨frm_back hk hR hA.frm hS hd hlo hvs, (hd.saved .rbx rfl).trans hA.rbx, words_back (sz := 32) (lo := 0)
    (fun i hi _ ↦ ws_back hk hR hA.frm.rsp hS hd (lo := lo) (by omega) hvs (r := (a, 32)) (by simp [ranges]) hi)
    (by decide) hA.clo⟩

omit hs hK hp in
/-- `SPAWN_HOOKS` across such a call. -/
theorem cell_back (hF : Frm M 112 (rt.budget + 56) (ranges tb a) pushed m0 0 c.st.data) {S lo : Nat}
    {vs : List (BitVec 64 × Nat)} {c' : OneThread X} (hS : S ≤ rt.budget + 56) (hd : Done M S vs c.st.data c'.st)
    (hlo : lo ≤ 64)
    (hvs : ∀ q, InWords vs q → (frameOf m0 112).toNat ≤ q.toNat ∧ q.toNat < (frameOf m0 112).toNat + lo)
    {os : List (Nat × Nat)} {f : Nat → Nat} (ho : (os.all fun p ↦ decide (0 ≤ p.1) && decide (p.1 + p.2 ≤ 16)) = true)
    (hw : Words c.st.data.dmem (spawnHooksCell tb) os f) : Words c'.st.data.dmem (spawnHooksCell tb) os f :=
  words_back (sz := 16) (lo := 0) (fun i hi _ ↦ ws_back hk hR hF.rsp hS hd (lo := lo) (by omega) hvs
    (r := (spawnHooksCell tb, 16)) (by simp [ranges]) hi) ho hw

/-- From the last drop's return. -/
theorem from73 (h : Ok rt Pk H I M0 σ1 d1 M K c)
    (hF : Frm M 112 (rt.budget + 56) (ranges tb a) pushed m0 8 c.st.data)
    (hcell : Words c.st.data.dmem (spawnHooksCell tb) cellW zeros) (h12 : reg c.st.data .r12 = 0#64)
    (hpc : c.st.pc = Host.addrOf (k + 73))
    (cont : ∀ c', Ok rt Pk H I M0 σ1 d1 M K c' → Done M (112 + (rt.budget + 56)) (ranges tb a) m0 c'.st →
      Words c'.st.data.dmem (spawnHooksCell tb) cellW zeros → Runs rt Pk tb H I J Post c') :
    Runs rt Pk tb H I J Post c := by
  refine h.body hs hK hk hR hp (vars := fun _ ↦ tb) (j := 0) w73 (by decide +kernel) hpc
    (body_match rfl ⟨rfl, rfl, rfl, trivial⟩ ⟨hF.rsp, h12, trivial⟩ trivial trivial trivial trivial)
    fun lf hlf s hh c' hc' ha hv ↦ ?_
  obtain rfl := List.mem_singleton.mp hlf
  exact cont c' hc' (hF.atRet hk h hs hR hh ha hv (by decide +kernel) (by decide +kernel) rfl)
    (hv.words hh.1 (body_wf hs h hk hR) (r := 2) rfl (by decide +kernel) (by decide +kernel)
      (hR.own (spawnHooksCell tb, 16) (by simp [ranges])) hcell)

/-- From the return of `SpawnHooks::drop`. -/
theorem from24 (h : Ok rt Pk H I M0 σ1 d1 M K c) (hA : At M rt.budget tb a m0 8 c.st.data)
    (hps : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DropHookSlice.code ks)
    (hcell : Words c.st.data.dmem (spawnHooksCell tb) cellW zeros)
    (hold : WordAt c.st.data.dmem (frameOf m0 112 + BitVec.ofNat 64 16) 8 0) (hpc : c.st.pc = Host.addrOf (k + 24))
    (cont : ∀ c', Ok rt Pk H I M0 σ1 d1 M K c' → Done M (112 + (rt.budget + 56)) (ranges tb a) m0 c'.st →
      Words c'.st.data.dmem (spawnHooksCell tb) cellW zeros → Runs rt Pk tb H I J Post c') :
    Runs rt Pk tb H I J Post c := by
  refine h.body hs hK hk hR hp (vars := fun _ ↦ tb) (j := 73) w24 (by decide +kernel) hpc
    (body_match rfl ⟨rfl, rfl, rfl, trivial⟩ ⟨hA.frm.rsp, hA.rbx.trans (BitVec.add_zero _).symm, trivial⟩ trivial
      trivial ⟨hold, hA.clo (0, 8) (by simp [cloW]), hA.clo (16, 8) (by simp [cloW]), trivial⟩ trivial)
    fun lf hlf s hh c1 h1 ha hv ↦ ?_
  obtain rfl := List.mem_singleton.mp hlf
  have hF := hA.frm.walk hk h hs hR (o' := 0) hh.1 ha hv (by decide +kernel) (by decide +kernel)
  have hcell1 := hv.words hh.1 (body_wf hs h hk hR) (r := 2) rfl (by decide +kernel) (by decide +kernel)
    (hR.own (spawnHooksCell tb, 16) (by simp [ranges])) hcell
  obtain ⟨hpc1, hret1⟩ := hF.callPc hk h1 ha hh.2.2
  have hk1 : Stk M c1.st.data (56 + rt.budget) := by
    have := hk.call hF.rsp (by decide) (by decide)
    rwa [show 0 + (rt.budget + 56) = 56 + rt.budget by omega] at this
  refine slice_run hs hK h1 hps hk1 (hpc1.trans (hps.label (j := 0) rfl)) ?_ fun c2 h2 hd ↦ ?_
  · refine (ha.reg hh.1 (r := .rsi) (v := .bin .shr .W64 (.bin .sub .W64 (.load 1 8 8) (.load 1 8 8)) (.lit 4))
      rfl).trans ?_
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.sub_self]
    simp
  · have hvs : ∀ q, InWords ([] : List (BitVec 64 × Nat)) q →
        (frameOf m0 112).toNat ≤ q.toNat ∧ q.toNat < (frameOf m0 112).toNat + 8 := fun q ⟨r, hr, _⟩ ↦ nomatch hr
    exact from73 hs hK hp hk hR h2 (frm_back hk hR hF (by omega) hd (by decide) hvs)
      (cell_back hk hR hF (by omega) hd (by decide) hvs (by decide) hcell1)
      ((hd.saved .r12 rfl).trans (ha.reg hh.1 (r := .r12) (v := .lit 0) rfl)) (hd.pc.trans hret1) cont

/-- From the return of `register`, or with the state byte `0`. -/
theorem from92 (h : Ok rt Pk H I M0 σ1 d1 M K c) (hA : At M rt.budget tb a m0 8 c.st.data)
    (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.SpawnHooksDrop.code kd)
    (hps : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DropHookSlice.code ks)
    (hal : Words c.st.data.dmem (spawnHooksCell tb) [(0, 8)] zeros)
    (h14 : reg c.st.data .r14 = spawnHooksCell tb) (h15 : reg c.st.data .r15 = 0#64)
    (hpc : c.st.pc = Host.addrOf (k + 92))
    (cont : ∀ c', Ok rt Pk H I M0 σ1 d1 M K c' → Done M (112 + (rt.budget + 56)) (ranges tb a) m0 c'.st →
      Words c'.st.data.dmem (spawnHooksCell tb) cellW zeros → Runs rt Pk tb H I J Post c') :
    Runs rt Pk tb H I J Post c := by
  have hle := hk.le
  have htop := hk.top
  have hf := frame_toNat hk
  refine h.body hs hK hk hR hp (vars := fun _ ↦ tb) (j := 24) w92 (by decide +kernel) hpc
    (body_match rfl ⟨rfl, rfl, rfl, trivial⟩ ⟨hA.frm.rsp, h14.trans (cell_eval (tb := tb) rfl).symm,
      hA.rbx.trans (BitVec.add_zero _).symm, h15, trivial⟩ trivial (cell_alias _ _)
      ⟨hal (0, 8) (by simp), trivial⟩ trivial) fun lf hlf s hh c1 h1 ha hv ↦ ?_
  obtain rfl := List.mem_singleton.mp hlf
  have hA1 := hA.walk hs hk hR (o' := 0) h hh.1 ha hv (by decide +kernel)
  have hfr : ∀ i < 8, M (frameOf m0 112 + BitVec.ofNat 64 (16 + i)) := fun i hi ↦ frame_own hk (by omega)
  have hcM := hR.own (spawnHooksCell tb, 16) (by simp [ranges])
  have w16 := written hh.1 ha (r := 0) (o := 16) (n := 8) (b := frameOf m0 112) (sz := 120) rfl (by decide)
    (v := .lit 0) (by decide +kernel) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide)) hfr
  have c0 := written hh.1 ha (r := 2) (o := 0) (n := 8) (b := spawnHooksCell tb) (sz := 16) rfl (by decide)
    (v := .lit 0) (by decide +kernel) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide)) fun i hi ↦ hcM _ (by omega)
  have c8 := written hh.1 ha (r := 2) (o := 8) (n := 1) (b := spawnHooksCell tb) (sz := 16) rfl (by decide)
    (v := .lit 0) (by decide +kernel) (by show (BitVec.ofNat 64 0).toNat < 256 ^ 1; decide) fun i hi ↦ hcM _ (by omega)
  have hcell1 : Words c1.st.data.dmem (spawnHooksCell tb) cellW zeros := fun o ho ↦ by
    simp only [cellW, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact c0
    · exact c8
  obtain ⟨hpc1, hret1⟩ := hA1.frm.callPc hk h1 ha hh.2.2
  have hk1 : Stk M c1.st.data (56 + rt.budget) := by
    have := hk.call hA1.frm.rsp (by decide) (by decide)
    rwa [show 0 + (rt.budget + 56) = 56 + rt.budget by omega] at this
  have hn : ∀ i < 8, (frameOf m0 112 + BitVec.ofNat 64 16 + BitVec.ofNat 64 i).toNat =
      (frameOf m0 112).toNat + (16 + i) := fun i hi ↦ by rw [addr_add, toNat_add_of_lt (by omega)]
  have hr1 : (rspOf c1.st.data).toNat = (frameOf m0 112).toNat := by
    rw [hA1.frm.rsp, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hnw : NoWrap (frameOf m0 112 + BitVec.ofNat 64 16) 8 := by
    have := hn 0 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    unfold NoWrap
    omega
  refine drop_run hs hK h1 (a := frameOf m0 112 + BitVec.ofNat 64 16) hpd hk1
    (hpc1.trans (hpd.label (j := 0) rfl)) (ha.reg hh.1 (r := .rdi) (v := .ptr 0 16) rfl)
    hnw (fun i hi ↦ by rw [addr_add]; exact hfr i hi) (fun i hi hq ↦ ?_) w16 fun c2 h2 hd hold ↦ ?_
  · rw [scratchRet_iff (by omega) (by omega), hn i hi] at hq
    omega
  · have hvs : ∀ q, InWords [(frameOf m0 112 + BitVec.ofNat 64 16, 8)] q →
        (frameOf m0 112).toNat ≤ q.toNat ∧ q.toNat < (frameOf m0 112).toNat + 24 := fun q ⟨r, hr, hq⟩ ↦ by
      obtain rfl := List.mem_singleton.mp hr
      obtain ⟨i, hi, rfl⟩ := inRange_off hq
      have hi : i < 8 := hi
      show _ ≤ (frameOf m0 112 + BitVec.ofNat 64 16 + BitVec.ofNat 64 i).toNat ∧ _
      rw [hn i hi]
      omega
    exact from24 hs hK hp hk hR h2 (hA1.back hk hR (by omega) hd (by decide) hvs) hps
      (cell_back hk hR hA1.frm (by omega) hd (by decide) hvs (by decide) hcell1) hold (hd.pc.trans hret1) cont

/-- From the return of `__tls_get_addr`: the state byte is `1`, so the destructor is registered. -/
theorem from14 (h : Ok rt Pk H I M0 σ1 d1 M K c) (hA : At M rt.budget tb a m0 8 c.st.data)
    (hpr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.SpawnHooksDrop.code kd)
    (hps : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DropHookSlice.code ks)
    (hslot : ∀ i < 8, H.ro (gotAddr "__cxa_thread_atexit_impl" + BitVec.ofNat 64 i))
    (hnz : (Kraken.label! "__cxa_thread_atexit_impl").toBitVec ≠ 0)
    (hal : Words c.st.data.dmem (spawnHooksCell tb) [(0, 8)] zeros)
    (hone : WordAt c.st.data.dmem (spawnHooksCell tb + BitVec.ofNat 64 8) 1 1) (hax : reg c.st.data .rax = tb)
    (h15 : reg c.st.data .r15 = 0#64) (hpc : c.st.pc = Host.addrOf (k + 14))
    (cont : ∀ c', Ok rt Pk H I M0 σ1 d1 M K c' → Done M (112 + (rt.budget + 56)) (ranges tb a) m0 c'.st →
      Words c'.st.data.dmem (spawnHooksCell tb) cellW zeros → Runs rt Pk tb H I J Post c') :
    Runs rt Pk tb H I J Post c := by
  refine h.body hs hK hk hR hp (vars := fun _ ↦ tb) (j := 92) w14 (by decide +kernel) hpc
    (body_match rfl ⟨rfl, rfl, rfl, trivial⟩ ⟨hA.frm.rsp, hax, hA.rbx.trans (BitVec.add_zero _).symm, trivial⟩ trivial
      (cell_alias _ _) ⟨hone, trivial⟩ trivial) fun lf hlf s hh c1 h1 ha hv ↦ ?_
  obtain rfl := List.mem_singleton.mp hlf
  have hA1 := hA.walk hs hk hR (o' := 0) h hh.1 ha hv (by decide +kernel)
  have hal1 := hv.words hh.1 (body_wf hs h hk hR) (r := 2) rfl (by decide +kernel) (by decide +kernel)
    (hR.own (spawnHooksCell tb, 16) (by simp [ranges])) hal
  obtain ⟨hpc1, hret1⟩ := hA1.frm.callPc hk h1 ha hh.2.2
  have hk1 : Stk M c1.st.data (rt.budget + 56) := by
    have := hk.call hA1.frm.rsp (by decide) (by decide)
    rwa [Nat.zero_add] at this
  refine h1.register hs hK hpr (Nat.le_refl rt.budget) hk1 hpc1 hslot hnz fun c2 h2 hb ↦ ?_
  have hd := hb.done
  have hvs : ∀ q, InWords ([] : List (BitVec 64 × Nat)) q →
      (frameOf m0 112).toNat ≤ q.toNat ∧ q.toNat < (frameOf m0 112).toNat + 8 := fun q ⟨r, hr, _⟩ ↦ nomatch hr
  exact from92 hs hK hp hk hR h2 (hA1.back hk hR (Nat.le_refl _) hd (by decide) hvs) hpd hps
    (cell_back hk hR hA1.frm (Nat.le_refl _) hd (by decide) hvs (by decide) hal1)
    ((hd.saved .r14 rfl).trans ((ha.reg hh.1 (r := .r14) (v := cellSym) rfl).trans (cell_eval (tb := tb) rfl)))
    ((hd.saved .r15 rfl).trans ((ha.reg hh.1 (r := .r15) (v := .reg .r15) rfl).trans h15)) (hd.pc.trans hret1) cont

omit hk hR in
/-- **The function**, called with the closure at `a` in RDI: `SPAWN_HOOKS` has an empty list and state `0` at its
return. -/
theorem hooks_run (h : Ok rt Pk H I M0 σ1 d1 M K c) (hk : Stk M c.st.data (112 + (rt.budget + 56)))
    (hR : Ranges H M c.st.data (112 + (rt.budget + 56)) (ranges tb a) [])
    (hpr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.SpawnHooksDrop.code kd)
    (hps : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DropHookSlice.code ks)
    (hslot : ∀ i < 8, H.ro (gotAddr "__cxa_thread_atexit_impl" + BitVec.ofNat 64 i))
    (hnz : (Kraken.label! "__cxa_thread_atexit_impl").toBitVec ≠ 0)
    (hti : ∀ q, InRange (addrOf spawnHooksTlsIndexLabel) 16 q → H.ro q)
    (htn : NoWrap (addrOf spawnHooksTlsIndexLabel) 16)
    (ht0 : WordAt d1 (addrOf spawnHooksTlsIndexLabel + 8#64) 8 0) (hdi : reg c.st.data .rdi = a)
    (hclo : Words c.st.data.dmem a [(0, 8), (16, 8), (24, 8)] zeros)
    (hal : WordAt c.st.data.dmem (spawnHooksCell tb) 8 0)
    (hone : WordAt c.st.data.dmem (spawnHooksCell tb + 8#64) 1 1) (hpc : c.st.pc = Host.addrOf (k + 0))
    (cont : ∀ c', Ok rt Pk H I M0 σ1 d1 M K c' → Done M (112 + (rt.budget + 56)) (ranges tb a) c.st.data c'.st →
      Words c'.st.data.dmem (spawnHooksCell tb) cellW zeros → Runs rt Pk tb H I J Post c') :
    Runs rt Pk tb H I J Post c := by
  have hcM := hR.own (spawnHooksCell tb, 16) (by simp [ranges])
  refine h.body hs hK hk hR hp (vars := fun _ ↦ tb) (j := 14) w0 (by decide +kernel) hpc
    (body_match rfl ⟨rfl, rfl, rfl, trivial⟩ ⟨frame_top.symm, hdi.trans (BitVec.add_zero _).symm, trivial⟩ trivial
      trivial ⟨hclo (24, 8) (by simp), trivial⟩ trivial) fun lf hlf s hh c1 h1 ha hv ↦ ?_
  obtain rfl := List.mem_singleton.mp hlf
  have hwf := body_wf (vars := fun _ ↦ tb) (ret := (Host.addrOf (k + 14)).toBitVec) hs h hk hR
  have hA1 : At M rt.budget tb a c.st.data 0 c1.st.data :=
    ⟨.entry hk h hs hR hh.1 ha hv (by decide +kernel) (by decide +kernel),
      (ha.reg hh.1 (r := .rbx) (v := .ptr 1 0) rfl).trans (BitVec.add_zero _),
      hv.words hh.1 hwf (r := 1) rfl (by decide +kernel) (by decide +kernel) (hR.own (a, 32) (by simp [ranges]))
        fun o ho ↦ hclo o (by
          simp only [cloW, List.mem_cons, List.not_mem_nil, or_false] at ho ⊢
          rcases ho with rfl | rfl <;> simp)⟩
  have hal0 : Words c.st.data.dmem (spawnHooksCell tb) [(0, 8)] zeros := fun o ho ↦ by
    obtain rfl := List.mem_singleton.mp ho
    show WordAt _ (spawnHooksCell tb + 0#64) 8 0
    rw [BitVec.add_zero]
    exact hal
  have hone0 : Words c.st.data.dmem (spawnHooksCell tb) [(8, 1)] fun _ ↦ 1 := fun o ho ↦ by
    obtain rfl := List.mem_singleton.mp ho
    exact hone
  have hal1 := hv.words hh.1 hwf (r := 2) rfl (by decide +kernel) (by decide +kernel) hcM hal0
  have hone1 := hv.words hh.1 hwf (r := 2) rfl (by decide +kernel) (by decide +kernel) hcM hone0
  obtain ⟨hpc1, hret1⟩ := hA1.frm.callPc hk h1 ha hh.2.2
  have hk1 : Stk M c1.st.data (rt.budget + 56) := by
    have := hk.call hA1.frm.rsp (by decide) (by decide)
    rwa [Nat.zero_add] at this
  refine h1.tls hs hK (Nat.le_add_right rt.budget 56) hk1 hpc1 (a := addrOf spawnHooksTlsIndexLabel)
    (ha.reg hh.1 (r := .rdi) (v := .label spawnHooksTlsIndexLabel) rfl) hti htn ht0 fun c2 h2 hb hax ↦ ?_
  have hd := hb.done
  have hvs : ∀ q, InWords ([] : List (BitVec 64 × Nat)) q →
      (frameOf c.st.data 112).toNat ≤ q.toNat ∧ q.toNat < (frameOf c.st.data 112).toNat + 8 :=
    fun q ⟨r, hr, _⟩ ↦ nomatch hr
  exact from14 hs hK hp hk hR h2 (hA1.back hk hR (Nat.le_refl _) hd (by decide) hvs) hpr hpd hps hslot hnz
    (cell_back hk hR hA1.frm (Nat.le_refl _) hd (by decide) hvs (by decide) hal1)
    (cell_back hk hR hA1.frm (Nat.le_refl _) hd (by decide) hvs (by decide) hone1 (8, 1) (by simp))
    (hax.trans (BitVec.add_zero _)) ((hd.saved .r15 rfl).trans (ha.reg hh.1 (r := .r15) (v := .lit 0) rfl))
    (hd.pc.trans hret1) cont

end

end

end ProverAsm.Runtime.Worker.Hooks
