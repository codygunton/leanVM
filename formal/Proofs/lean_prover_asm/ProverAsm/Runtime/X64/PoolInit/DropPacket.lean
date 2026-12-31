module

public import Bridge.ProverX64V3Clmul.Code.Std.LifecyclePacket
public meta import Bridge.ProverX64V3Clmul.Code.Std.LifecyclePacket
public import Bridge.ProverX64V3Clmul.Code.Std.ArcDropSlow
public meta import Bridge.ProverX64V3Clmul.Code.Std.ArcDropSlow
public import ProverAsm.Runtime.X64.PoolInit.RefusedEnd
public import ProverAsm.Runtime.X64.Spawn.DropKit
public meta import Bridge.ProverAsm.Statement.Runtime.Libc
import ProverAsm.Heavy
import all Kraken.X64.Semantics

/-!
# The packet of a refused thread dropped (x86-64)

`drop_packet_spec`: `Arc::<Packet<()>>::drop_slow` meets `DropPacketSpec`. It drops the packet's value (`drop_value_spec`: a `Packet` with no scope
and no result, where the code only stores the tag of "no result" again), then the weak count, the last one, and frees the block.

Regions of the walks: `0` the frame and the return address; `1` the value or the packet; `2` the GOT slot of `free`, read only.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Topo ProverAsm.Runtime.Spawn
open ProverAsm.Runtime.Hrk (word_written inRange_off)
open ProverX64V3Clmul.Std

set_option Elab.async false

@[expose] public section

/-- **`drop_glue::<Packet<()>>`** of a value at RDI with no scope and no result. -/
def DropValueSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! LifecyclePacket.entryLabel)
    (fun m ↦ CallOk rt S σ [] m ∧ OutOk σ S m (reg m .rdi) 32 ∧ WordAt m.dmem (reg m .rdi) 8 0 ∧ WordAt m.dmem (reg m .rdi + 8#64) 8 0)
    (fun m m' ↦ Eff rt S σ σ (InRange (reg m .rdi) 32) [] [] m m')

/-- The registers that a drop function with a frame of 32 bytes keeps there, and the return address. -/
def saves32 (m0 : MachineData) : List (Nat × BitVec 64) := [(16, reg m0 .rbx), (24, reg m0 .r14), (32, (retOf m0).toBitVec)]

def valueS : SState :=
  { init [64, 32] [(.rsp, .ptr 0 56), (.rdi, .ptr 1 0)] with known := [⟨1, 0, 8, .lit 0⟩, ⟨1, 8, 8, .lit 0⟩] }
def arcS : SState := { init [40, 48, 8] [(.rsp, .ptr 0 32), (.rdi, .ptr 1 0)] with roRegions := [2] }
def arcBackS : SState :=
  { init [40, 48, 8] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)] [(gotLabel "free", 2)] with
    known := [⟨1, 8, 8, .lit 1⟩, ⟨2, 0, 8, .label "free"⟩], roRegions := [2] }

end

sym_walk dValue := run LifecyclePacket.code LifecyclePacket.jumpTargets [] 0 valueS
sym_walk dPack := run ArcDropSlow.code ArcDropSlow.jumpTargets [] 0 arcS
sym_walk dPackB := run ArcDropSlow.code ArcDropSlow.jumpTargets [] 7 arcBackS

public section

theorem saves32_in {m0 : MachineData} : savesIn 32 8 (saves32 m0) := fun q hq ↦ by
  simp only [saves32, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> simp

/-- **They are in the frame after the entry's walk.** -/
theorem saves32_start [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {take ws rs wins R : List Topo.Blk} {m0 m1 : MachineData}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {Sy : SState} (h : Fn rt S 32 σ0 take ws rs m0) (hw : Wins take wins)
    (hR : σ0.live.Perm (take ++ R)) (hm : Match (Spawn.env 32 ws wins rs m0 vars ret m0) Sy m1)
    (hs : SameOutside m0.dmem m1.dmem (InLim (Spawn.env 32 ws wins rs m0 vars ret m0) [(0, 0, 32)]))
    (h1 : ∀ i < 8, findWrite 0 (16 + i) Sy.mem = some (.reg .rbx, i)) (h2 : ∀ i < 8, findWrite 0 (24 + i) Sy.mem = some (.reg .r14, i)) :
    Saves 32 m0 (saves32 m0) m1 := fun q hq ↦ by
  have pushed : ∀ (o : Nat) (r : Reg64), o + 8 ≤ 40 → (∀ i < 8, findWrite 0 (o + i) Sy.mem = some (.reg r, i)) →
      WordAt m1.dmem (frm 32 m0 + BitVec.ofNat 64 o) 8 (reg m0 r).toNat := fun o r ho hw ↦
    word_written hm (r := 0) (b := frm 32 m0) (sz := 40) rfl ho (v := .reg r) hw (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  simp only [saves32, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact pushed 16 .rbx (by decide) h1
  · exact pushed 24 .r14 (by decide) h2
  · exact h.keep (lim := [(0, 0, 32)]) (Body.start h.pre hR) hw ⟨⟨_, rfl, rfl⟩, trivial⟩ hs rfl (Nat.le_refl 40) h.ret_word

variable [Host] {rt : Runtime} {S S0 k : Nat}

/-- **The drop of the value**, with 56 bytes of stack. -/
theorem drop_value_spec (hp : NativeRustcX64.Placed LifecyclePacket.code k) (hS : 56 ≤ S) : DropValueSpec rt S := by
  rintro σ0 m0 ⟨h1, h2, h3, h4⟩
  rw [show Kraken.label! LifecyclePacket.entryLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  have h : Fn rt S 56 σ0 [] [(reg m0 .rdi, 32)] [] m0 :=
    { ok := h1, hF := hS, wsA := List.pairwise_singleton _ _, rs := fun _ h ↦ (nomatch h), wr := fun _ _ _ h ↦ (nomatch h),
      ws := fun w hw ↦ by
        obtain rfl := List.mem_singleton.1 hw
        exact ⟨h2, Nat.zero_lt_succ _, offBlks_nil⟩ }
  have hm0 : Match (Spawn.env 56 [(reg m0 .rdi, 32)] [] [] m0 (fun _ ↦ 0) 0 m0) valueS m0 :=
    cut_match (sizes := [64, 32]) (regs := [(.rsp, .ptr 0 56), (.rdi, .ptr 1 0)]) (labs := []) (bounds := [])
      (aliases := []) (known := [⟨1, 0, 8, .lit 0⟩, ⟨1, 8, 8, .lit 0⟩]) (ro := []) rfl ⟨rfl, rfl, trivial⟩
      ⟨(frm_top 56 m0).symm, (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
      ⟨⟨reg m0 .rdi, 0#64, rfl, rfl, at0 h3⟩, ⟨reg m0 .rdi, 0#64, rfl, rfl, h4⟩, trivial⟩
  refine h.step hp (Body.start h.pre (R := σ0.live) (List.Perm.refl _)) wins_nil dValue ⟨trivial, trivial⟩ rfl hm0
    [(0, 0, 56), (1, 0, 32)] ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, trivial⟩ (by decide +kernel) ⟨fun st' hh hB _ ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hh
  dsimp only at hm hpc
  refine .done _ ⟨ret_pc rfl h.ret_word hpc, ((hm.regs .rsp (.ptr 0 64) rfl).trans (ptr_frm 64)).trans (frm_ret 56 m0),
    h.eff hB (.refl _) (.refl _) (fun p hp ↦ inBlks_single.mp hp) (fun r hr ↦ ?_) (hm.df.trans h1.1.2.1)⟩
  cases r <;> first
    | (cases hr; done)
    | exact hm.regs .rbx (.reg .rbx) rfl
    | exact hm.regs .rbp (.reg .rbp) rfl
    | exact hm.regs .r12 (.reg .r12) rfl
    | exact hm.regs .r13 (.reg .r13) rfl
    | exact hm.regs .r14 (.reg .r14) rfl
    | exact hm.regs .r15 (.reg .r15) rfl

/-- **The drop of the packet**, with 88 bytes of stack, and `S0` for `free`. -/
theorem drop_packet_spec (hp : NativeRustcX64.Placed ArcDropSlow.code k) (hv : DropValueSpec rt 56) (hf : FreeSpec rt S0)
    (hS : 88 ≤ S) (hS0 : S0 ≤ S) : DropPacketSpec rt S := by
  rintro σ0 pk m0 ⟨h1, hdi, h2, h3, h4, h5⟩
  rw [show Kraken.label! dropPacketLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  have hl : "free" ∈ runtimeSyms := by simp [runtimeSyms]
  obtain ⟨g1, g2, g3⟩ := got_slot h1 hl
  have h : Fn rt S 32 σ0 [(pk, 48)] [] [(gotAddr "free", 8)] m0 :=
    { ok := h1, hF := by omega, wsA := .nil, ws := fun _ h ↦ (nomatch h), wr := fun _ h ↦ (nomatch h),
      rs := fun w hw ↦ by
        obtain rfl := List.mem_singleton.1 hw
        exact ⟨g2, Nat.zero_lt_succ _, g3⟩ }
  obtain ⟨R, hR⟩ := h1.2.1
  have hB0 : Body rt σ0 [(pk, 48)] (Wr S [] m0) R m0 σ0 [(pk, 48)] m0 := Body.start h.pre hR
  have hmem : (pk, 48) ∈ [(pk, 48)] := List.mem_singleton_self _
  have hnw : NoWrap pk 48 := (hB0.at_.2.1.2.2 _ (hB0.mem_live hmem)).2.1
  have hw : Wins [(pk, 48)] [(pk, 48)] := wins_one hnw (by decide) fun i hi ↦ ⟨_, hmem, Hrk.inRange_at hnw hi⟩
  have hm0 : Match (Spawn.env 32 [] [(pk, 48)] [(gotAddr "free", 8)] m0 (fun _ ↦ 0) (Host.addrOf (k + 7)).toBitVec m0) arcS m0 :=
    cut_match (sizes := [40, 48, 8]) (regs := [(.rsp, .ptr 0 32), (.rdi, .ptr 1 0)]) (labs := []) (bounds := [])
      (aliases := []) (known := []) (ro := [2]) rfl ⟨rfl, rfl, rfl, trivial⟩
      ⟨(frm_top 32 m0).symm, hdi.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial trivial
  refine h.step hp hB0 hw dPack ⟨rfl, trivial⟩ rfl hm0 [(0, 0, 32)] ⟨⟨_, rfl, rfl⟩, trivial⟩ (by decide +kernel)
    ⟨fun st1 hh1 hB1 hs1 ↦ ?_, trivial⟩
  obtain ⟨hm1, -, hpc1⟩ := hh1
  dsimp only at hm1 hpc1
  have hr1 : rspOf st1.data = frm 32 m0 := (hm1.regs .rsp (.ptr 0 0) rfl).trans ((ptr_frm 0).trans (BitVec.add_zero _))
  have hdi1 : reg st1.data .rdi = pk + BitVec.ofNat 64 16 := hm1.regs .rdi (.ptr 1 16) rfl
  have hd1 := hm1.df.trans h1.1.2.1
  have hsv1 := saves32_start h hw hR hm1 hs1 (by decide +kernel) (by decide +kernel)
  have hk1 : ∀ {o x : Nat}, o + 8 ≤ 48 → WordAt m0.dmem (pk + BitVec.ofNat 64 o) 8 x → WordAt st1.data.dmem (pk + BitVec.ofNat 64 o) 8 x :=
    fun {o x} ho hx ↦ hx.of_agree fun i hi ↦ hs1 _ fun hp ↦ h.scr_zone (h.lim_frm (Nat.le_refl _) hp).2.2
      (.inr (.inr ⟨_, hmem, part_in hnw ho hi⟩))
  -- the value
  have ho1 : OutOk σ0 56 st1.data (pk + BitVec.ofNat 64 16) 32 := outOk_part (h.blk_out hB1 hr1 (S' := 56) (by omega) hmem) (by decide)
  have hw16 := hk1 (o := 16) (by decide) h4
  have hw24 := hk1 (o := 24) (by decide) h5
  refine Eventually.bind (Spec.apply (hv σ0) hpc1.1 ⟨h.callOk hB1 hr1 (by omega) rfl hd1 (tk := []) (L' := [(pk, 48)]) (.refl _),
    by rw [hdi1]; exact ho1, by rw [hdi1]; exact hw16, by rw [hdi1, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]; exact hw24⟩)
    fun st2 ⟨hpc2, hr2, e2⟩ ↦ ?_
  rw [hdi1] at e2
  have hG2 : ∀ p, InRange (pk + BitVec.ofNat 64 16) 32 p → InBlks [(pk, 48)] p := fun p hp ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_off hp
    exact ⟨_, hmem, part_in hnw (by decide) hi⟩
  have hB2 : Body rt σ0 [(pk, 48)] (Wr S [] m0) R m0 σ0 [(pk, 48)] st2.data :=
    h.back hB1 e2 hr1 (by omega) (L' := [(pk, 48)]) (.refl _) fun p hp ↦ .inr (hG2 p hp)
  have hsv2 := h.saves_call hB1 e2 hr1 (by omega) (L' := [(pk, 48)]) (.refl _)
    (fun p hp hs ↦ h.scr_zone hs (.inr (.inr (hG2 p hp)))) saves32_in hsv1
  have hw2 : WordAt st2.data.dmem (pk + BitVec.ofNat 64 8) 8 1 :=
    e2.word (h.callOk hB1 hr1 (by omega) rfl hd1 (tk := []) (L' := [(pk, 48)]) (.refl _)).1.1
      (callerBytes_part (h.blk_out hB1 hr1 (S' := 56) (by omega) hmem).1 (by decide)) (fun i hi hq ↦ by
        have hn : pk.toNat + 48 ≤ 2 ^ 64 := hnw
        rw [Sym.inRange_iff (part_nw hnw (by decide)), addr_add, ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega),
          ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)] at hq
        omega) (fun _ _ ↦ not_inBlks_nil) (hk1 (by decide) h3)
  have hsr : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r := e2.post.1.1
  -- the weak count, and the block
  have hslot := h.rs_word hB2 (r := (gotAddr "free", 8)) (List.mem_singleton_self _) (o := 0) (Nat.le_refl 8) (at0 g1)
  have hm2 : Match (Spawn.env 32 [] [(pk, 48)] [(gotAddr "free", 8)] m0 (fun _ ↦ 0) 0 st2.data) arcBackS st2.data :=
    cut_match (sizes := [40, 48, 8]) (regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]) (labs := [(gotLabel "free", 2)]) (bounds := [])
      (aliases := []) (known := [⟨1, 8, 8, .lit 1⟩, ⟨2, 0, 8, .label "free"⟩]) (ro := [2]) rfl ⟨rfl, rfl, rfl, trivial⟩
      ⟨(hr2.trans (congrArg (· + 8#64) hr1)).trans (ptr_frm 8).symm, (hsr .rbx rfl).trans (hm1.regs .rbx (.ptr 1 0) rfl), trivial⟩
      ⟨rfl, trivial⟩ trivial trivial ⟨⟨pk, 1#64, rfl, rfl, hw2⟩, ⟨_, _, rfl, rfl, hslot⟩, trivial⟩
  refine h.step hp hB2 hw dPackB ⟨trivial, trivial, trivial⟩ (hpc2.trans hpc1.2) hm2 [(0, 0, 8), (1, 0, 48)]
    ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, trivial⟩ (by decide +kernel) ⟨fun st3 hh3 _ _ ↦ ?_, fun st3 hh3 hB3 hs3 ↦ ?_, trivial⟩
  · -- the packet is not at the last address
    have h6 := of_decide_eq_true (eq64.symm.trans hh3.2.1.1)
    have h7 : pk + 0#64 = 18446744073709551615#64 := h6
    have h8 : pk.toNat + 48 ≤ 2 ^ 64 := hnw
    rw [BitVec.add_zero] at h7
    rw [h7] at h8
    exact absurd h8 (by decide)
  obtain ⟨hm3, -, hpc3⟩ := hh3
  dsimp only at hm3 hpc3
  have hr3 : rspOf st3.data = rspOf m0 := (hm3.regs .rsp (.ptr 0 32) rfl).trans ((ptr_frm 32).trans (frm_top 32 m0))
  have hdi3 : reg st3.data .rdi = pk := (hm3.regs .rdi (.ptr 1 0) rfl).trans (BitVec.add_zero _)
  have hrt := h.saves_walk (lim := [(0, 0, 8), (1, 0, 48)]) hB2 hw ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, trivial⟩ hs3 rfl saves32_in hsv2
    (32, (retOf m0).toBitVec) (by simp [saves32])
  rw [frm_top] at hrt
  refine (free_apply hf hpc3 (h.tailOk hB3 hr3 hS0 (hm3.df.trans e2.df) (L' := []) (.refl _)) hdi3).mono fun st4 ⟨hpc4, hr4, σ4, e4⟩ ↦ ?_
  have hB4 := h.tail_back hB3 e4 hr3 hS0 (L' := []) (.refl _) fun _ h ↦ h.elim
  refine ⟨hpc4.trans (tail_ret hr3 hrt), hr4.trans (congrArg (· + 8#64) hr3), σ4, h.eff hB4 hR (.refl _)
    (fun p hp ↦ absurd hp not_inBlks_nil) (fun r hr ↦ (e4.post.1.1 r hr).trans ?_) e4.df⟩
  have ld : ∀ q ∈ saves32 m0, (Sym.load 0 q.1 8).eval (Spawn.env 32 [] [(pk, 48)] [(gotAddr "free", 8)] m0 (fun _ ↦ 0) 0 st2.data) = q.2 :=
    fun q hq ↦ load_frm rfl (hsv2 q hq)
  cases r <;> first
    | (cases hr; done)
    | exact (hm3.regs .rbx (.load 0 16 8) rfl).trans (ld (16, reg m0 .rbx) (by simp [saves32]))
    | exact (hm3.regs .r14 (.load 0 24 8) rfl).trans (ld (24, reg m0 .r14) (by simp [saves32]))
    | exact (hm3.regs .rbp (.reg .rbp) rfl).trans ((hsr .rbp rfl).trans (hm1.regs .rbp (.reg .rbp) rfl))
    | exact (hm3.regs .r12 (.reg .r12) rfl).trans ((hsr .r12 rfl).trans (hm1.regs .r12 (.reg .r12) rfl))
    | exact (hm3.regs .r13 (.reg .r13) rfl).trans ((hsr .r13 rfl).trans (hm1.regs .r13 (.reg .r13) rfl))
    | exact (hm3.regs .r15 (.reg .r15) rfl).trans ((hsr .r15 rfl).trans (hm1.regs .r15 (.reg .r15) rfl))

end

#guard_axioms drop_value_spec
#guard_axioms drop_packet_spec

end ProverAsm.Runtime.X64.PoolInit
