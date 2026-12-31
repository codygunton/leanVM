module

public import Bridge.ProverX64V3Clmul.Code.Std.VecVec
public meta import Bridge.ProverX64V3Clmul.Code.Std.VecVec
public import Bridge.ProverX64V3Clmul.Code.Std.SpawnhookChildSpawnHooks
public meta import Bridge.ProverX64V3Clmul.Code.Std.SpawnhookChildSpawnHooks
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Runtime.X64.Spawn.DropKit
public import ProverAsm.Runtime.X64.Spawn.HooksDrop
public meta import ProverAsm.Runtime.X64.Spawn.Contract
public import ProverAsm.Heavy
import all Kraken.X64.Semantics

/-!
# `drop_glue` of the hooks that a new thread would run, with no hook

No code of the prover registers a spawn hook, so a new thread's `ChildSpawnHooks` is an empty `Vec`, at `0`, and an empty list of hooks,
at `24`. `child_hooks_spec`: the drop frees nothing. `empty_vec_spec`: the drop of an empty `Vec` with no memory only reads.

Regions of the walks: `0` the frame and the return address; `1` the `Vec`, read only, or the `ChildSpawnHooks`.
-/

namespace ProverAsm.Runtime.Spawn.HooksEmpty

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk
open ProverAsm.Runtime.Topo ProverX64V3Clmul.Std
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt)

@[expose] public section

/-! ## The contracts -/

/-- **`drop_glue::<Vec<Box<dyn FnOnce() + Send>>>`** of an empty `Vec` with no memory, at RDI. -/
def EmptyVecSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! VecVec.entryLabel)
    (fun m ↦ CallOk rt S σ [] m ∧ CallerBytes σ S m (reg m .rdi) 24 ∧ WordAt m.dmem (reg m .rdi) 8 0 ∧ WordAt m.dmem (reg m .rdi + 16#64) 8 0)
    (fun m m' ↦ Eff rt S σ σ NoG [] [] m m')

/-- **`drop_glue::<ChildSpawnHooks>`** at RDI, with no hook. -/
def ChildHooksSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! SpawnhookChildSpawnHooks.entryLabel)
    (fun m ↦ CallOk rt S σ [] m ∧ OutOk σ S m (reg m .rdi) 32 ∧ WordAt m.dmem (reg m .rdi) 8 0 ∧ WordAt m.dmem (reg m .rdi + 16#64) 8 0 ∧
      WordAt m.dmem (reg m .rdi + 24#64) 8 0)
    (fun m m' ↦ Eff rt S σ σ (InRange (reg m .rdi) 32) [] [] m m')

/-! ## The walks' states -/

def vecS : SState :=
  { init [64, 24] [(.rsp, .ptr 0 56), (.rdi, .ptr 1 0)] with known := [⟨1, 0, 8, .lit 0⟩, ⟨1, 16, 8, .lit 0⟩], roRegions := [1] }
def childS : SState := init [40, 32] [(.rsp, .ptr 0 32), (.rdi, .ptr 1 0)]
def childBackS : SState :=
  { init [40, 32] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r15, .ptr 1 24)] with known := [⟨1, 24, 8, .lit 0⟩] }

end

set_option Elab.async false

sym_walk wVec := run VecVec.code VecVec.jumpTargets [] 0 vecS
sym_walk wChild := run SpawnhookChildSpawnHooks.code SpawnhookChildSpawnHooks.jumpTargets [] 0 childS
sym_walk wBack := run SpawnhookChildSpawnHooks.code SpawnhookChildSpawnHooks.jumpTargets [] 8 childBackS

public section

variable [Host] {rt : Runtime} {S k : Nat}

/-- **The drop of an empty `Vec`**, with 56 bytes of stack. -/
theorem empty_vec_spec (hp : NativeRustcX64.Placed VecVec.code k) (hS : 56 ≤ S) : EmptyVecSpec rt S := by
  rintro σ0 m0 ⟨h1, h2, h3, h4⟩
  rw [show Kraken.label! VecVec.entryLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  have h : Fn rt S 56 σ0 [] [] [(reg m0 .rdi, 24)] m0 :=
    { ok := h1, hF := hS, wsA := .nil, ws := fun _ h ↦ (nomatch h), wr := fun _ h ↦ (nomatch h),
      rs := fun w hw ↦ by
        obtain rfl := List.mem_singleton.1 hw
        exact ⟨h2, Nat.zero_lt_succ _, offBlks_nil⟩ }
  have hm0 : Match (env 56 [] [] [(reg m0 .rdi, 24)] m0 (fun _ ↦ 0) 0 m0) vecS m0 :=
    cut_match (sizes := [64, 24]) (regs := [(.rsp, .ptr 0 56), (.rdi, .ptr 1 0)]) (labs := []) (bounds := [])
      (aliases := []) (known := [⟨1, 0, 8, .lit 0⟩, ⟨1, 16, 8, .lit 0⟩]) (ro := [1]) rfl ⟨rfl, rfl, trivial⟩
      ⟨(frm_top 56 m0).symm, (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
      ⟨⟨reg m0 .rdi, 0#64, rfl, rfl, at0 h3⟩, ⟨reg m0 .rdi, 0#64, rfl, rfl, h4⟩, trivial⟩
  refine h.step hp (Body.start h.pre (R := σ0.live) (List.Perm.refl _)) wins_nil wVec ⟨trivial, trivial⟩ rfl hm0
    [(0, 0, 56)] ⟨⟨_, rfl, rfl⟩, trivial⟩ (by decide +kernel) ⟨fun st' hh hB _ ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hh
  dsimp only at hm hpc
  refine .done _ ⟨ret_pc rfl h.ret_word hpc, ((hm.regs .rsp (.ptr 0 64) rfl).trans (ptr_frm 64)).trans (frm_ret 56 m0),
    h.eff hB (.refl _) (.refl _) (fun p hp ↦ absurd hp not_inBlks_nil) (fun r hr ↦ ?_) (hm.df.trans h1.1.2.1)⟩
  cases r <;> first
    | (cases hr; done)
    | exact hm.regs .rbx (.reg .rbx) rfl
    | exact hm.regs .rbp (.reg .rbp) rfl
    | exact hm.regs .r12 (.reg .r12) rfl
    | exact hm.regs .r13 (.reg .r13) rfl
    | exact hm.regs .r14 (.reg .r14) rfl
    | exact hm.regs .r15 (.reg .r15) rfl

/-- The registers that `drop_glue::<ChildSpawnHooks>` keeps in its frame, and the return address. -/
@[expose] def childSaves (m0 : MachineData) : List (Nat × BitVec 64) :=
  [(8, reg m0 .rbx), (16, reg m0 .r14), (24, reg m0 .r15), (32, (retOf m0).toBitVec)]

/-- **The drop of a new thread's hooks**, with 88 bytes of stack. -/
theorem child_hooks_spec (hp : NativeRustcX64.Placed SpawnhookChildSpawnHooks.code k) (hh : HooksDropSpec rt 56) (hv : EmptyVecSpec rt 56)
    (hS : 88 ≤ S) : ChildHooksSpec rt S := by
  rintro σ0 m0 ⟨h1, h2, h3, h4, h5⟩
  rw [show Kraken.label! SpawnhookChildSpawnHooks.entryLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  have h : Fn rt S 32 σ0 [] [(reg m0 .rdi, 32)] [] m0 :=
    { ok := h1, hF := by omega, wsA := List.pairwise_singleton _ _, rs := fun _ h ↦ (nomatch h), wr := fun _ _ _ h ↦ (nomatch h),
      ws := fun w hw ↦ by
        obtain rfl := List.mem_singleton.1 hw
        exact ⟨h2, Nat.zero_lt_succ _, offBlks_nil⟩ }
  have hws : (reg m0 .rdi, 32) ∈ [(reg m0 .rdi, 32)] := List.mem_singleton_self _
  have hnw := h2.1.2.1
  have hm0 : Match (env 32 [(reg m0 .rdi, 32)] [] [] m0 (fun _ ↦ 0) (Host.addrOf (k + 8)).toBitVec m0) childS m0 :=
    cut_match (sizes := [40, 32]) (regs := [(.rsp, .ptr 0 32), (.rdi, .ptr 1 0)]) (labs := []) (bounds := [])
      (aliases := []) (known := []) (ro := []) rfl ⟨rfl, rfl, trivial⟩
      ⟨(frm_top 32 m0).symm, (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial trivial
  have hin : ∀ {o : Nat}, o + 8 ≤ 32 → ∀ i < 8, InBlks [(reg m0 .rdi, 32)] (reg m0 .rdi + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun ho i hi ↦ ⟨_, hws, part_in hnw ho hi⟩
  refine h.step hp (Body.start h.pre (R := σ0.live) (List.Perm.refl _)) wins_nil wChild ⟨rfl, trivial⟩ rfl hm0
    [(0, 0, 32)] ⟨⟨_, rfl, rfl⟩, trivial⟩ (by decide +kernel) ⟨fun st1 hh1 hB1 hs1 ↦ ?_, trivial⟩
  obtain ⟨hm1, -, hpc1⟩ := hh1
  dsimp only at hm1 hpc1
  have hr1 : rspOf st1.data = frm 32 m0 := (hm1.regs .rsp (.ptr 0 0) rfl).trans ((ptr_frm 0).trans (BitVec.add_zero _))
  have hdi1 : reg st1.data .rdi = reg m0 .rdi + BitVec.ofNat 64 24 := hm1.regs .rdi (.ptr 1 24) rfl
  have hd1 := hm1.df.trans h1.1.2.1
  -- a word of the hooks that a walk leaves
  have hk1 : ∀ {o : Nat}, o + 8 ≤ 32 → WordAt m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8 0 →
      WordAt st1.data.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8 0 := fun ho hw ↦ keep_off hs1 (fun i hi hl ↦
    (h.ws_byte (hin ho i hi)).2.2 (h.lim_frm (Nat.le_refl _) hl).2.2) hw
  have pushed : ∀ (o : Nat) (r : Reg64), o + 8 ≤ 40 → (∀ i < 8, findWrite 0 (o + i) wChild.S0.mem = some (.reg r, i)) →
      WordAt st1.data.dmem (frm 32 m0 + BitVec.ofNat 64 o) 8 (reg m0 r).toNat := fun o r ho hw ↦
    word_written hm1 (r := 0) (b := frm 32 m0) (sz := 40) rfl ho (v := .reg r) hw (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  have hsv1 : Saves 32 m0 (childSaves m0) st1.data := fun q hq ↦ by
    simp only [childSaves, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pushed 8 .rbx (by decide) (by decide +kernel)
    · exact pushed 16 .r14 (by decide) (by decide +kernel)
    · exact pushed 24 .r15 (by decide) (by decide +kernel)
    · exact h.keep (lim := [(0, 0, 32)]) (Body.start h.pre (R := σ0.live) (List.Perm.refl _)) wins_nil ⟨⟨_, rfl, rfl⟩, trivial⟩ hs1 rfl
        (Nat.le_refl 40) h.ret_word
  have hsi : savesIn 32 8 (childSaves m0) := fun q hq ↦ by
    simp only [childSaves, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> simp
  -- the list of hooks
  have ho1 : OutOk σ0 56 st1.data (reg m0 .rdi + BitVec.ofNat 64 24) 8 := outOk_part (h.ws_out hB1 hr1 (S' := 56) (by omega) hws) (by decide)
  refine Eventually.bind (Spec.apply (hh σ0) hpc1.1 ⟨h.callOk hB1 hr1 (by omega) rfl hd1 (tk := []) (L' := []) (.refl _),
    by rw [hdi1]; exact ho1, by rw [hdi1]; exact hk1 (by decide) h5⟩) fun st2 ⟨hpc2, hr2, e2, hw2⟩ ↦ ?_
  rw [hdi1] at e2 hw2
  have hG2 : ∀ p, InRange (reg m0 .rdi + BitVec.ofNat 64 24) 8 p → InBlks [(reg m0 .rdi, 32)] p := fun p hp ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_off hp
    exact hin (by decide) i hi
  have hB2 := h.back hB1 e2 hr1 (by omega) (L' := []) (.refl _) fun p hp ↦ .inl (.inr (hG2 p hp))
  have hsv2 := h.saves_call hB1 e2 hr1 (by omega) (L' := []) (.refl _) (fun p hp ↦ (h.ws_byte (hG2 p hp)).2.2) hsi hsv1
  have hk2 : ∀ {o : Nat}, o + 8 ≤ 24 → WordAt st1.data.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8 0 →
      WordAt st2.data.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8 0 := fun {o} ho hw ↦
    h.call_ws hB1 e2 hr1 (by omega) (L' := []) (.refl _) (hin (by omega)) (fun i hi hq ↦ by
      have hn : (reg m0 .rdi).toNat + 32 ≤ 2 ^ 64 := hnw
      rw [Sym.inRange_iff (part_nw hnw (by decide)), addr_add, toNat_add_of_lt (by omega), toNat_add_of_lt (by omega)] at hq
      omega) hw
  have hsr : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r := e2.post.1.1
  -- the `Vec`
  have hm2 : Match (env 32 [(reg m0 .rdi, 32)] [] [] m0 (fun _ ↦ 0) 0 st2.data) childBackS st2.data :=
    cut_match (sizes := [40, 32]) (regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r15, .ptr 1 24)]) (labs := []) (bounds := [])
      (aliases := []) (known := [⟨1, 24, 8, .lit 0⟩]) (ro := []) rfl ⟨rfl, rfl, trivial⟩
      ⟨(hr2.trans (congrArg (· + 8#64) hr1)).trans (ptr_frm 8).symm, (hsr .rbx rfl).trans (hm1.regs .rbx (.ptr 1 0) rfl),
        (hsr .r15 rfl).trans (hm1.regs .r15 (.ptr 1 24) rfl), trivial⟩ trivial trivial trivial ⟨⟨reg m0 .rdi, 0#64, rfl, rfl, hw2⟩, trivial⟩
  refine h.step hp hB2 wins_nil wBack ⟨trivial, trivial⟩ (hpc2.trans hpc1.2) hm2 [(0, 0, 8)] ⟨⟨_, rfl, rfl⟩, trivial⟩ (by decide +kernel)
    ⟨fun st3 hh3 hB3 hs3 ↦ ?_, trivial⟩
  obtain ⟨hm3, -, hpc3⟩ := hh3
  dsimp only at hm3 hpc3
  have hr3 : rspOf st3.data = rspOf m0 := (hm3.regs .rsp (.ptr 0 32) rfl).trans ((ptr_frm 32).trans (frm_top 32 m0))
  have hdi3 : reg st3.data .rdi = reg m0 .rdi := (hm3.regs .rdi (.ptr 1 0) rfl).trans (BitVec.add_zero _)
  have hsv3 := h.saves_walk (lim := [(0, 0, 8)]) hB2 wins_nil ⟨⟨_, rfl, rfl⟩, trivial⟩ hs3 rfl hsi hsv2
  have hk3 : ∀ {o : Nat}, o + 8 ≤ 32 → WordAt st2.data.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8 0 →
      WordAt st3.data.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8 0 := fun ho hw ↦ keep_off hs3 (fun i hi hl ↦
    (h.ws_byte (hin ho i hi)).2.2 (h.lim_frm (by decide) hl).2.2) hw
  have hrt := hsv3 (32, (retOf m0).toBitVec) (by simp [childSaves])
  rw [frm_top] at hrt
  have hd3 := hm3.df.trans e2.df
  refine (Spec.apply (hv σ0) hpc3 ⟨h.tailOk hB3 hr3 (by omega) hd3 (tk := []) (L' := []) (.refl _), ?_, ?_, ?_⟩).mono
    fun st4 ⟨hpc4, hr4, e4⟩ ↦ ?_
  · rw [hdi3]
    have := callerBytes_part (o := 0) (n := 24) (h.ws_tail (S' := 56) hB3 hr3 (by omega) hws).1 (by decide)
    rwa [BitVec.add_zero] at this
  · rw [hdi3]
    have := hk3 (o := 0) (by decide) (hk2 (by decide) (hk1 (by decide) (at0 h3)))
    rwa [BitVec.add_zero] at this
  · rw [hdi3]
    exact hk3 (o := 16) (by decide) (hk2 (by decide) (hk1 (by decide) h4))
  · have hB4 := h.tail_back hB3 e4 hr3 (by omega) (L' := []) (.refl _) fun _ h ↦ h.elim
    refine ⟨hpc4.trans (tail_ret hr3 hrt), hr4.trans (congrArg (· + 8#64) hr3), h.eff hB4 (.refl _) (.refl _)
      (fun p hp ↦ inBlks_single.mp hp) (fun r hr ↦ (e4.post.1.1 r hr).trans ?_) e4.df⟩
    have ld : ∀ q ∈ childSaves m0, (Sym.load 0 q.1 8).eval (env 32 [(reg m0 .rdi, 32)] [] [] m0 (fun _ ↦ 0) 0 st2.data) = q.2 :=
      fun q hq ↦ load_frm rfl (hsv2 q hq)
    cases r <;> first
      | (cases hr; done)
      | exact (hm3.regs .rbx (.load 0 8 8) rfl).trans (ld (8, reg m0 .rbx) (by simp [childSaves]))
      | exact (hm3.regs .r14 (.load 0 16 8) rfl).trans (ld (16, reg m0 .r14) (by simp [childSaves]))
      | exact (hm3.regs .r15 (.load 0 24 8) rfl).trans (ld (24, reg m0 .r15) (by simp [childSaves]))
      | exact (hm3.regs .rbp (.reg .rbp) rfl).trans ((hsr .rbp rfl).trans (hm1.regs .rbp (.reg .rbp) rfl))
      | exact (hm3.regs .r12 (.reg .r12) rfl).trans ((hsr .r12 rfl).trans (hm1.regs .r12 (.reg .r12) rfl))
      | exact (hm3.regs .r13 (.reg .r13) rfl).trans ((hsr .r13 rfl).trans (hm1.regs .r13 (.reg .r13) rfl))

end

#guard_axioms empty_vec_spec
#guard_axioms child_hooks_spec

end ProverAsm.Runtime.Spawn.HooksEmpty
