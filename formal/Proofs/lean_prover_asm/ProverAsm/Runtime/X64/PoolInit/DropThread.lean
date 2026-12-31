module

public import Bridge.ProverX64V3Clmul.Code.Runtime.ThreadInnerDropSlow
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.ThreadInnerDropSlow
public import ProverAsm.Runtime.X64.PoolInit.RefusedEnd
public import ProverAsm.Runtime.X64.Spawn.DropBlocks
public meta import Bridge.ProverAsm.Statement.Runtime.Libc
import ProverAsm.Heavy
import all Kraken.X64.Semantics

/-!
# The `Thread` of a refused thread dropped (x86-64)

`drop_thread_spec`: `Arc::<thread::Inner>::drop_slow` meets `DropThreadSpec`. The drop of the name's `CString` writes a zero byte at its start
and frees it. Then the weak count, the last one, is dropped and the block freed.

Regions of the walks: `0` the frame and the return address; `1` the `Thread`; `2` the first byte of the name (in the walk before its `free`);
the last one the GOT slot of `free`, read only.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Topo ProverAsm.Runtime.Spawn
open ProverX64V3Clmul.Runtime

set_option Elab.async false

@[expose] public section

/-- The registers that the function keeps in its frame, and the return address. -/
def threadSaves (m0 : MachineData) : List (Nat × BitVec 64) := [(16, reg m0 .rbx), (24, reg m0 .rbp), (32, (retOf m0).toBitVec)]

/-- At the entry: `.var 0` is the name's length. -/
def dropThreadS : SState :=
  { init [40, 48, 1, 8] [(.rsp, .ptr 0 32), (.rdi, .ptr 1 0)] [(gotLabel "free", 3)] with
    known := [⟨1, 24, 8, .ptr 2 0⟩, ⟨1, 32, 8, .var 0⟩, ⟨3, 0, 8, .label "free"⟩], roRegions := [3] }
/-- After the name's `free`. -/
def dropThreadBackS : SState :=
  { init [40, 48, 8] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)] [(gotLabel "free", 2)] with
    known := [⟨1, 8, 8, .lit 1⟩, ⟨2, 0, 8, .label "free"⟩], roRegions := [2] }

end

sym_walk dThread := run ThreadInnerDropSlow.code ThreadInnerDropSlow.jumpTargets [] 0 dropThreadS
sym_walk dThreadB := run ThreadInnerDropSlow.code ThreadInnerDropSlow.jumpTargets [] 14 dropThreadBackS

public section

variable [Host] {rt : Runtime} {S S0 k : Nat}

/-- **The drop of the `Thread`**, with 32 bytes of stack above that of `free`. -/
theorem drop_thread_spec (hp : NativeRustcX64.Placed ThreadInnerDropSlow.code k) (hf : FreeSpec rt S0) (hS : 32 + S0 ≤ S) :
    DropThreadSpec rt S := by
  rintro σ0 t nm l m0 ⟨h1, hdi, h2, h3, h4, h5⟩
  rw [show Kraken.label! dropThreadLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  obtain ⟨g1, g2, g3⟩ := got_slot h1 (show "free" ∈ runtimeSyms by simp [runtimeSyms])
  have h : Fn rt S 32 σ0 [(t, 48), (nm, l)] [] [(gotAddr "free", 8)] m0 :=
    { ok := h1, hF := by omega, wsA := .nil, ws := fun _ h ↦ (nomatch h), wr := fun _ h ↦ (nomatch h),
      rs := fun w hw ↦ by
        obtain rfl := List.mem_singleton.1 hw
        exact ⟨g2, Nat.zero_lt_succ _, g3⟩ }
  obtain ⟨R, hR⟩ := h1.2.1
  have hB0 : Body rt σ0 [(t, 48), (nm, l)] (Wr S [] m0) R m0 σ0 [(t, 48), (nm, l)] m0 := Body.start h.pre hR
  have ht : (t, 48) ∈ [(t, 48), (nm, l)] := .head _
  have hn : (nm, l) ∈ [(t, 48), (nm, l)] := .tail _ (.head _)
  obtain ⟨-, hnt, -⟩ := hB0.at_.2.1.2.2 _ (hB0.mem_live ht)
  obtain ⟨-, hnn, n0, l63, l1, -⟩ := hB0.at_.2.1.2.2 _ (hB0.mem_live hn)
  dsimp only at hnt hnn n0 l63 l1
  have hap : Apart t 48 nm l := (List.pairwise_cons.1 hB0.apart).1 _ (.head _)
  have hw0 : Wins [(t, 48), (nm, l)] [(t, 48), (nm, 1)] := by
    refine ⟨fun w hw ↦ ?_, List.pairwise_cons.2 ⟨fun w hw ↦ ?_, List.pairwise_singleton _ _⟩⟩
    · rcases List.mem_cons.1 hw with rfl | hw
      · exact ⟨hnt, Nat.zero_lt_succ _, fun i hi ↦ ⟨_, ht, Hrk.inRange_at hnt hi⟩⟩
      · obtain rfl := List.mem_singleton.1 hw
        refine ⟨?_, Nat.zero_lt_succ _, fun i hi ↦ ⟨_, hn, Hrk.inRange_at hnn (Nat.lt_of_lt_of_le hi l1)⟩⟩
        unfold NoWrap at hnn ⊢
        omega
    · obtain rfl := List.mem_singleton.1 hw
      show Apart t 48 nm 1
      unfold Apart at hap ⊢
      omega
  have hl : (BitVec.ofNat 64 l).toNat = l := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hm0 : Match (Spawn.env 32 [] [(t, 48), (nm, 1)] [(gotAddr "free", 8)] m0 (fun _ ↦ BitVec.ofNat 64 l)
      (Host.addrOf (k + 14)).toBitVec m0) dropThreadS m0 :=
    cut_match (sizes := [40, 48, 1, 8]) (regs := [(.rsp, .ptr 0 32), (.rdi, .ptr 1 0)]) (labs := [(gotLabel "free", 3)]) (bounds := [])
      (aliases := []) (known := [⟨1, 24, 8, .ptr 2 0⟩, ⟨1, 32, 8, .var 0⟩, ⟨3, 0, 8, .label "free"⟩]) (ro := [3]) rfl
      ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨(frm_top 32 m0).symm, hdi.trans (BitVec.add_zero _).symm, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
      ⟨⟨t, nm, rfl, BitVec.add_zero _, h4⟩, ⟨t, BitVec.ofNat 64 l, rfl, rfl, by rw [hl]; exact h5⟩, ⟨_, _, rfl, rfl, at0 g1⟩, trivial⟩
  -- the name's address is not 0, and it has a length
  have c1 : ∀ {E : Env}, E.base 2 = nm → ((SBool.cmp .eq .W64 (.bin .and .W64 (.ptr 2 0) (.ptr 2 0)) (.lit 0)).eval E) = true → False :=
    fun hE hc ↦ n0 (by
      have h6 := (and64.symm.trans (of_decide_eq_true (eq64.symm.trans hc))).trans (show _ = (0 : BitVec 64) from rfl)
      have h7 : nm + 0#64 = 0 := by rw [← hE]; exact h6
      rwa [BitVec.add_zero] at h7)
  have c2 : ∀ {E : Env}, (Sym.var 0).eval E = BitVec.ofNat 64 l → ((SBool.cmp .eq .W64 (.var 0) (.lit 0)).eval E) = true → False := fun {E} hE hc ↦ by
    have h6 : (Sym.var 0).eval E = 0#64 := of_decide_eq_true (eq64.symm.trans hc)
    have h7 := congrArg BitVec.toNat (hE.symm.trans h6)
    rw [hl] at h7
    exact absurd (h7.trans (show (0#64).toNat = 0 from rfl)) (by omega)
  refine h.step hp hB0 hw0 dThread ⟨trivial, trivial, trivial, trivial, trivial, trivial, rfl, trivial⟩ rfl hm0 [(0, 0, 32), (1, 0, 48), (2, 0, 1)]
    ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, trivial⟩ (by decide +kernel)
    ⟨fun _ hh _ _ ↦ (c1 rfl hh.2.1.2.1).elim, fun _ hh _ _ ↦ (c1 rfl hh.2.1.2.2.1).elim, fun _ hh _ _ ↦ (c1 rfl hh.2.1.2.2.1).elim,
      fun _ hh _ _ ↦ (c2 rfl hh.2.1.2.1).elim, fun _ hh _ _ ↦ (c2 rfl hh.2.1.2.2.1).elim, fun _ hh _ _ ↦ (c2 rfl hh.2.1.2.2.1).elim,
      fun st1 hh1 hB1 hs1 ↦ ?_, trivial⟩
  obtain ⟨hm1, -, hpc1⟩ := hh1
  dsimp only at hm1 hpc1
  have hr1 : rspOf st1.data = frm 32 m0 := (hm1.regs .rsp (.ptr 0 0) rfl).trans ((ptr_frm 0).trans (BitVec.add_zero _))
  have hdi1 : reg st1.data .rdi = nm := (hm1.regs .rdi (.ptr 2 0) rfl).trans (BitVec.add_zero _)
  have hsi : savesIn 32 8 (threadSaves m0) := fun q hq ↦ by
    simp only [threadSaves, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp
  have hsv1 : Saves 32 m0 (threadSaves m0) st1.data := fun q hq ↦ by
    simp only [threadSaves, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pushed (o := 16) hm1 .rbx (by decide) (by decide +kernel)
    · exact pushed (o := 24) hm1 .rbp (by decide) (by decide +kernel)
    · exact h.keep (lim := [(0, 0, 32), (1, 0, 48), (2, 0, 1)]) hB0 hw0 ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, trivial⟩ hs1 rfl (Nat.le_refl 40) h.ret_word
  have w1 : WordAt st1.data.dmem (t + BitVec.ofNat 64 8) 8 1 :=
    word_left hm1 (r := 1) (b := t) (sz := 48) rfl (by decide) (by decide +kernel) h3
  -- the name
  have hL1 : [(t, 48), (nm, l)].Perm ([(nm, l)] ++ [(t, 48)]) := .swap _ _ _
  refine Eventually.bind (free_apply hf hpc1.1 (h.callOk hB1 hr1 (S' := S0) (by omega) rfl (hm1.df.trans h1.1.2.1) hL1) hdi1)
    fun st2 ⟨hpc2, hr2, σ2, e2⟩ ↦ ?_
  have hB2 : Body rt σ0 [(t, 48), (nm, l)] (Wr S [] m0) R m0 σ2 [(t, 48)] st2.data := h.back hB1 e2 hr1 (by omega) hL1 fun _ h ↦ h.elim
  have hsv2 := h.saves_call hB1 e2 hr1 (by omega) hL1 (fun _ h ↦ h.elim) hsi hsv1
  have w2 : WordAt st2.data.dmem (t + BitVec.ofNat 64 8) 8 1 :=
    h.call_blk hB1 e2 hr1 (by omega) hL1 (List.mem_singleton_self _) (by decide) (fun _ h ↦ h.elim) w1
  have hsr : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r := e2.post.1.1
  -- the block
  have hw2 : Wins [(t, 48)] [(t, 48)] := hB2.wins_of (.refl _)
  have hslot := h.rs_word hB2 (r := (gotAddr "free", 8)) (List.mem_singleton_self _) (o := 0) (Nat.le_refl 8) (at0 g1)
  have hm2 : Match (Spawn.env 32 [] [(t, 48)] [(gotAddr "free", 8)] m0 (fun _ ↦ 0) 0 st2.data) dropThreadBackS st2.data :=
    cut_match (sizes := [40, 48, 8]) (regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]) (labs := [(gotLabel "free", 2)]) (bounds := [])
      (aliases := []) (known := [⟨1, 8, 8, .lit 1⟩, ⟨2, 0, 8, .label "free"⟩]) (ro := [2]) rfl ⟨rfl, rfl, rfl, trivial⟩
      ⟨(hr2.trans (congrArg (· + 8#64) hr1)).trans (ptr_frm 8).symm, (hsr .rbx rfl).trans (hm1.regs .rbx (.ptr 1 0) rfl), trivial⟩
      ⟨rfl, trivial⟩ trivial trivial ⟨⟨t, 1#64, rfl, rfl, w2⟩, ⟨_, _, rfl, rfl, hslot⟩, trivial⟩
  refine h.step hp hB2 hw2 dThreadB ⟨trivial, trivial, trivial⟩ (hpc2.trans hpc1.2) hm2 [(0, 0, 8), (1, 0, 48)]
    ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, trivial⟩ (by decide +kernel) ⟨fun st3 hh3 _ _ ↦ ?_, fun st3 hh3 hB3 hs3 ↦ ?_, trivial⟩
  · -- the block is not at the last address
    have h7 : t + 0#64 = 18446744073709551615#64 := of_decide_eq_true (eq64.symm.trans hh3.2.1.1)
    have h8 : t.toNat + 48 ≤ 2 ^ 64 := hnt
    rw [BitVec.add_zero] at h7
    rw [h7] at h8
    exact absurd h8 (by decide)
  obtain ⟨hm3, -, hpc3⟩ := hh3
  dsimp only at hm3 hpc3
  have hr3 : rspOf st3.data = rspOf m0 := (hm3.regs .rsp (.ptr 0 32) rfl).trans ((ptr_frm 32).trans (frm_top 32 m0))
  have hdi3 : reg st3.data .rdi = t := (hm3.regs .rdi (.ptr 1 0) rfl).trans (BitVec.add_zero _)
  have hrt := h.saves_walk (lim := [(0, 0, 8), (1, 0, 48)]) hB2 hw2 ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, trivial⟩ hs3 rfl hsi hsv2
    (32, (retOf m0).toBitVec) (by simp [threadSaves])
  rw [frm_top] at hrt
  refine (free_apply hf hpc3 (h.tailOk hB3 hr3 (by omega) (hm3.df.trans e2.df) (L' := []) (.refl _)) hdi3).mono
    fun st4 ⟨hpc4, hr4, σ4, e4⟩ ↦ ?_
  have hB4 := h.tail_back hB3 e4 hr3 (by omega) (L' := []) (.refl _) fun _ h ↦ h.elim
  refine ⟨hpc4.trans (tail_ret hr3 hrt), hr4.trans (congrArg (· + 8#64) hr3), σ4, h.eff hB4 hR (.refl _)
    (fun p hp ↦ absurd hp not_inBlks_nil) (fun r hr ↦ (e4.post.1.1 r hr).trans ?_) e4.df⟩
  have ld : ∀ q ∈ threadSaves m0, (Sym.load 0 q.1 8).eval (Spawn.env 32 [] [(t, 48)] [(gotAddr "free", 8)] m0 (fun _ ↦ 0) 0 st2.data) = q.2 :=
    fun q hq ↦ load_frm rfl (hsv2 q hq)
  cases r <;> first
    | (cases hr; done)
    | exact (hm3.regs .rbx (.load 0 16 8) rfl).trans (ld (16, reg m0 .rbx) (by simp [threadSaves]))
    | exact (hm3.regs .rbp (.load 0 24 8) rfl).trans (ld (24, reg m0 .rbp) (by simp [threadSaves]))
    | exact (hm3.regs .r12 (.reg .r12) rfl).trans ((hsr .r12 rfl).trans (hm1.regs .r12 (.reg .r12) rfl))
    | exact (hm3.regs .r13 (.reg .r13) rfl).trans ((hsr .r13 rfl).trans (hm1.regs .r13 (.reg .r13) rfl))
    | exact (hm3.regs .r14 (.reg .r14) rfl).trans ((hsr .r14 rfl).trans (hm1.regs .r14 (.reg .r14) rfl))
    | exact (hm3.regs .r15 (.reg .r15) rfl).trans ((hsr .r15 rfl).trans (hm1.regs .r15 (.reg .r15) rfl))

end

#guard_axioms drop_thread_spec

end ProverAsm.Runtime.X64.PoolInit
