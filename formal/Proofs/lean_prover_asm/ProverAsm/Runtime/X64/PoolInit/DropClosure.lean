module

public import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1Closure1
public meta import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1Closure1
public import ProverAsm.Runtime.X64.PoolInit.DropPacket
public import ProverAsm.Runtime.X64.Spawn.HooksEmpty
import ProverAsm.Heavy
import all Kraken.X64.Semantics

/-!
# The closure of a refused thread dropped (x86-64)

`drop_closure_spec`: `drop_glue` of the closure that a new thread would run. It has no hook, and it holds one of the two references to the
packet, which it drops. It frees nothing: the closure's block is its caller's.

Regions of the walks: `0` the frame and the return address; `1` the closure; `2` the packet's count.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Topo ProverAsm.Runtime.Spawn
open ProverAsm.Runtime.Hrk (word_written inRange_off)
open ProverX64V3Clmul.Pool

set_option Elab.async false

@[expose] public section

/-- **`drop_glue` of a new thread's closure** at RDI, which has no hook and one of the two references to the packet `pk`. -/
def DropClosureSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ pk, Spec (Kraken.label! dropClosureLabel)
    (fun m ↦ CallOk rt S σ [] m ∧ OutOk σ S m (reg m .rdi) 64 ∧ OutOk σ S m pk 8 ∧ Apart (reg m .rdi) 64 pk 8 ∧
      WordAt m.dmem (reg m .rdi) 8 0 ∧ WordAt m.dmem (reg m .rdi + 16#64) 8 0 ∧ WordAt m.dmem (reg m .rdi + 24#64) 8 0 ∧
      WordAt m.dmem (reg m .rdi + 56#64) 8 pk.toNat ∧ WordAt m.dmem pk 8 2)
    (fun m m' ↦ Eff rt S σ σ (InBlks [(reg m .rdi, 64), (pk, 8)]) [] [] m m' ∧ WordAt m'.dmem pk 8 1)

def dropClosS : SState := init [40, 64, 8] [(.rsp, .ptr 0 32), (.rdi, .ptr 1 0)]
def dropClosBackS : SState :=
  { init [40, 64, 8] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)] with known := [⟨1, 56, 8, .ptr 2 0⟩, ⟨2, 0, 8, .lit 2⟩] }

end

sym_walk dClos := run Closure0Closure1Closure1.code Closure0Closure1Closure1.jumpTargets [] 0 dropClosS
sym_walk dClosB := run Closure0Closure1Closure1.code Closure0Closure1Closure1.jumpTargets [] 6 dropClosBackS

public section

variable [Host] {rt : Runtime} {S k : Nat}

/-- **The drop of the closure**, with 120 bytes of stack. -/
theorem drop_closure_spec (hp : NativeRustcX64.Placed Closure0Closure1Closure1.code k) (hh : HooksEmpty.ChildHooksSpec rt 88)
    (hS : 120 ≤ S) : DropClosureSpec rt S := by
  rintro σ0 pk m0 ⟨h1, h2, h3, ha, w0, w16, w24, w56, wp⟩
  rw [show Kraken.label! dropClosureLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  have h : Fn rt S 32 σ0 [] [(reg m0 .rdi, 64), (pk, 8)] [] m0 :=
    { ok := h1, hF := by omega, rs := fun _ h ↦ (nomatch h), wr := fun _ _ _ h ↦ (nomatch h)
      wsA := List.pairwise_cons.2 ⟨fun w hw ↦ by
        obtain rfl := List.mem_singleton.1 hw
        exact ha, List.pairwise_singleton _ _⟩
      ws := fun w hw ↦ by
        rcases List.mem_cons.1 hw with rfl | hw
        · exact ⟨h2, Nat.zero_lt_succ _, offBlks_nil⟩
        · obtain rfl := List.mem_singleton.1 hw
          exact ⟨h3, Nat.zero_lt_succ _, offBlks_nil⟩ }
  have hB0 : Body rt σ0 [] (Wr S [(reg m0 .rdi, 64), (pk, 8)] m0) σ0.live m0 σ0 [] m0 := Body.start h.pre (List.Perm.refl _)
  have hf : (reg m0 .rdi, 64) ∈ [(reg m0 .rdi, 64), (pk, 8)] := .head _
  have hpk : (pk, 8) ∈ [(reg m0 .rdi, 64), (pk, 8)] := .tail _ (.head _)
  have hnw : NoWrap (reg m0 .rdi) 64 := h2.1.2.1
  have hnp : NoWrap pk 8 := h3.1.2.1
  have hin : ∀ {o : Nat}, o + 8 ≤ 64 → ∀ i < 8, InBlks [(reg m0 .rdi, 64), (pk, 8)] (reg m0 .rdi + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun ho i hi ↦ ⟨_, hf, part_in hnw ho hi⟩
  have hinp : ∀ i < 8, InBlks [(reg m0 .rdi, 64), (pk, 8)] (pk + BitVec.ofNat 64 i) := fun i hi ↦ ⟨_, hpk, Hrk.inRange_at hnp hi⟩
  have hm0 : Match (Spawn.env 32 [(reg m0 .rdi, 64), (pk, 8)] [] [] m0 (fun _ ↦ 0) (Host.addrOf (k + 6)).toBitVec m0) dropClosS m0 :=
    cut_match (sizes := [40, 64, 8]) (regs := [(.rsp, .ptr 0 32), (.rdi, .ptr 1 0)]) (labs := []) (bounds := [])
      (aliases := []) (known := []) (ro := []) rfl ⟨rfl, rfl, rfl, trivial⟩
      ⟨(frm_top 32 m0).symm, (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial trivial
  refine h.step hp hB0 wins_nil dClos ⟨rfl, trivial⟩ rfl hm0 [(0, 0, 32)] ⟨⟨_, rfl, rfl⟩, trivial⟩ (by decide +kernel)
    ⟨fun st1 hh1 hB1 hs1 ↦ ?_, trivial⟩
  obtain ⟨hm1, -, hpc1⟩ := hh1
  dsimp only at hm1 hpc1
  have hr1 : rspOf st1.data = frm 32 m0 := (hm1.regs .rsp (.ptr 0 0) rfl).trans ((ptr_frm 0).trans (BitVec.add_zero _))
  have hdi1 : reg st1.data .rdi = reg m0 .rdi := (hm1.regs .rdi (.ptr 1 0) rfl).trans (BitVec.add_zero _)
  have hd1 := hm1.df.trans h1.1.2.1
  have hsv1 := saves32_start h (wins_nil (L := [])) (List.Perm.refl _) hm1 hs1 (by decide +kernel) (by decide +kernel)
  have hk1 : ∀ {a : BitVec 64} {x : Nat}, (∀ i < 8, InBlks [(reg m0 .rdi, 64), (pk, 8)] (a + BitVec.ofNat 64 i)) → WordAt m0.dmem a 8 x →
      WordAt st1.data.dmem a 8 x := fun hi hw ↦ keep_off hs1 (fun i hi' hl ↦
    (h.ws_byte (hi i hi')).2.2 (h.lim_frm (Nat.le_refl _) hl).2.2) hw
  have hin0 : ∀ i < 8, InBlks [(reg m0 .rdi, 64), (pk, 8)] (reg m0 .rdi + BitVec.ofNat 64 i) := fun i hi ↦ by
    have := hin (o := 0) (by decide) i hi
    rwa [BitVec.add_zero] at this
  -- the hooks
  have ho1 := h.ws_out hB1 hr1 (S' := 88) (by omega) hf
  have ho1' : OutOk σ0 88 st1.data (reg m0 .rdi) 32 := by
    have := outOk_part (o := 0) (n := 32) ho1 (by decide)
    rwa [BitVec.add_zero] at this
  refine Eventually.bind (Spec.apply (hh σ0) hpc1.1 ⟨h.callOk hB1 hr1 (by omega) rfl hd1 (tk := []) (L' := []) (.refl _), by
    rw [hdi1]
    exact ⟨ho1', hk1 hin0 w0, hk1 (hin (o := 16) (by decide)) w16, hk1 (hin (o := 24) (by decide)) w24⟩⟩) fun st2 ⟨hpc2, hr2, e2⟩ ↦ ?_
  rw [hdi1] at e2
  have h32 : NoWrap (reg m0 .rdi) 32 := by
    unfold NoWrap at hnw ⊢
    omega
  have hG2 : ∀ p, InRange (reg m0 .rdi) 32 p → InBlks [(reg m0 .rdi, 64), (pk, 8)] p := fun p hp ↦ ⟨_, hf, Nat.lt_trans hp (show 32 < 64 by decide)⟩
  have hB2 := h.back hB1 e2 hr1 (by omega) (L' := []) (.refl _) fun p hp ↦ .inl (.inr (hG2 p hp))
  have hsv2 := h.saves_call hB1 e2 hr1 (by omega) (L' := []) (.refl _) (fun p hp ↦ (h.ws_byte (hG2 p hp)).2.2) saves32_in hsv1
  have hw56 : WordAt st2.data.dmem (reg m0 .rdi + BitVec.ofNat 64 56) 8 pk.toNat :=
    h.call_ws hB1 e2 hr1 (by omega) (L' := []) (.refl _) (hin (by decide)) (fun i hi hq ↦ by
      have hn : (reg m0 .rdi).toNat + 64 ≤ 2 ^ 64 := hnw
      rw [Sym.inRange_iff h32, addr_add, ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)] at hq
      omega) (hk1 (hin (by decide)) w56)
  have hwp : WordAt st2.data.dmem pk 8 2 := h.call_ws hB1 e2 hr1 (by omega) (L' := []) (.refl _) hinp
    (fun i hi hq ↦ Hrk.not_inRange_of_apart hnw hnp ha (Nat.lt_trans hq (by decide)) (Hrk.inRange_at hnp hi)) (hk1 hinp wp)
  have hsr : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r := e2.post.1.1
  -- the packet's count
  have hm2 : Match (Spawn.env 32 [(reg m0 .rdi, 64), (pk, 8)] [] [] m0 (fun _ ↦ 0) 0 st2.data) dropClosBackS st2.data :=
    cut_match (sizes := [40, 64, 8]) (regs := [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]) (labs := []) (bounds := [])
      (aliases := []) (known := [⟨1, 56, 8, .ptr 2 0⟩, ⟨2, 0, 8, .lit 2⟩]) (ro := []) rfl ⟨rfl, rfl, rfl, trivial⟩
      ⟨(hr2.trans (congrArg (· + 8#64) hr1)).trans (ptr_frm 8).symm, (hsr .r14 rfl).trans (hm1.regs .r14 (.ptr 1 0) rfl), trivial⟩
      trivial trivial trivial ⟨⟨reg m0 .rdi, pk, rfl, BitVec.add_zero _, hw56⟩, ⟨pk, 2#64, rfl, rfl, at0 hwp⟩, trivial⟩
  refine h.step hp hB2 wins_nil dClosB ⟨trivial, trivial⟩ (hpc2.trans hpc1.2) hm2 [(0, 0, 8), (2, 0, 8)]
    ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, trivial⟩ (by decide +kernel) ⟨fun st3 hh3 hB3 _ ↦ ?_, trivial⟩
  obtain ⟨hm3, -, hpc3⟩ := hh3
  dsimp only at hm3 hpc3
  have ld : ∀ q ∈ saves32 m0, (Sym.load 0 q.1 8).eval (Spawn.env 32 [(reg m0 .rdi, 64), (pk, 8)] [] [] m0 (fun _ ↦ 0) 0 st2.data) = q.2 :=
    fun q hq ↦ load_frm rfl (hsv2 q hq)
  have hw3 := word_written hm3 (r := 2) (o := 0) (n := 8) (b := pk) (sz := 8) rfl (by decide) (v := .lit 1)
    (by decide +kernel) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hw3
  refine .done _ ⟨ret_pc rfl (hsv2 (32, (retOf m0).toBitVec) (by simp [saves32])) hpc3,
    ((hm3.regs .rsp (.ptr 0 40) rfl).trans (ptr_frm 40)).trans (frm_ret 32 m0),
    h.eff hB3 (.refl _) (.refl _) (fun p hp ↦ hp) (fun r hr ↦ ?_) (hm3.df.trans e2.df), hw3⟩
  cases r <;> first
    | (cases hr; done)
    | exact (hm3.regs .rbx (.load 0 16 8) rfl).trans (ld (16, reg m0 .rbx) (by simp [saves32]))
    | exact (hm3.regs .r14 (.load 0 24 8) rfl).trans (ld (24, reg m0 .r14) (by simp [saves32]))
    | exact (hm3.regs .rbp (.reg .rbp) rfl).trans ((hsr .rbp rfl).trans (hm1.regs .rbp (.reg .rbp) rfl))
    | exact (hm3.regs .r12 (.reg .r12) rfl).trans ((hsr .r12 rfl).trans (hm1.regs .r12 (.reg .r12) rfl))
    | exact (hm3.regs .r13 (.reg .r13) rfl).trans ((hsr .r13 rfl).trans (hm1.regs .r13 (.reg .r13) rfl))
    | exact (hm3.regs .r15 (.reg .r15) rfl).trans ((hsr .r15 rfl).trans (hm1.regs .r15 (.reg .r15) rfl))

end

#guard_axioms drop_closure_spec

end ProverAsm.Runtime.X64.PoolInit
