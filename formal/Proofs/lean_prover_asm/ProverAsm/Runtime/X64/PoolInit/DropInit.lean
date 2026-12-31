module

public import Bridge.ProverX64V3Clmul.Code.Runtime.ThreadInitDrop
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.ThreadInitDrop
public import ProverAsm.Runtime.X64.PoolInit.DropClosure
public import ProverAsm.Runtime.X64.PoolInit.DropThread
public import ProverAsm.Runtime.X64.Spawn.HooksDrop
public meta import ProverAsm.Runtime.X64.PoolInit.RefusedEnd
public meta import Bridge.ProverAsm.Statement.Runtime.Libc
import ProverAsm.Heavy
import all Kraken.X64.Semantics

/-!
# The start block of a refused thread dropped (x86-64)

`drop_init_spec`: `drop_glue::<Box<ThreadInit>>` meets `DropInitSpec`. It drops one of the two references to the `Thread`, calls the closure's
drop function through its vtable, and frees the closure's block and the start block. `refusedDrops`: the three drop functions of a refused
thread, from the C library's `free` alone.

Regions of the walks: `0` the frame and the return address; then the start block, the closure, the packet and the `Thread`, the first two while
they are held; then, read only, the vtable and the GOT slot of `free`.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Topo ProverAsm.Runtime.Spawn
open ProverX64V3Clmul.Runtime

set_option Elab.async false

@[expose] public section

/-- The registers that the function keeps in its frame, and the return address. -/
def initSaves (m0 : MachineData) : List (Nat × BitVec 64) :=
  [(8, reg m0 .rbx), (16, reg m0 .r12), (24, reg m0 .r14), (32, reg m0 .r15), (40, reg m0 .rbp), (48, (retOf m0).toBitVec)]

/-- At the entry. -/
def dropInitS : SState :=
  { init [56, 24, 64, 48, 48, 32, 8] [(.rsp, .ptr 0 48), (.rdi, .ptr 1 0)] [(gotLabel "free", 6)] with
    known := [⟨1, 0, 8, .ptr 4 0⟩, ⟨1, 8, 8, .ptr 2 0⟩, ⟨1, 16, 8, .ptr 5 0⟩, ⟨4, 0, 8, .lit 2⟩, ⟨5, 0, 8, .label dropClosureLabel⟩,
      ⟨5, 8, 8, .lit 64⟩, ⟨6, 0, 8, .label "free"⟩], roRegions := [5, 6] }
/-- After the closure's drop. -/
def dropInitClosS : SState :=
  { init [56, 24, 64, 48, 48, 32, 8] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, .ptr 2 0), (.r12, .ptr 5 0)] [(gotLabel "free", 6)] with
    known := [⟨5, 8, 8, .lit 64⟩, ⟨6, 0, 8, .label "free"⟩], roRegions := [5, 6] }
/-- After the `free` of the closure's block. -/
def dropInitFreeS : SState :=
  { init [56, 24, 48, 48, 32, 8] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)] [(gotLabel "free", 5)] with
    known := [⟨5, 0, 8, .label "free"⟩], roRegions := [4, 5] }

end

sym_walk dInit := run ThreadInitDrop.code ThreadInitDrop.jumpTargets [21] 0 dropInitS
sym_walk dInitC := run ThreadInitDrop.code ThreadInitDrop.jumpTargets [] 21 dropInitClosS
sym_walk dInitF := run ThreadInitDrop.code ThreadInitDrop.jumpTargets [] 26 dropInitFreeS

public section

/-- The words of the packet that no call writes, and those of the `Thread`, with the counts. -/
theorem packet_words {d d' : DataMem} {pk : BitVec 64} {n n' : Nat} (h : PacketLeft d pk n) (h0 : WordAt d' pk 8 n')
    (hk : ∀ {o v : Nat}, 8 ≤ o → o + 8 ≤ 48 → WordAt d (pk + BitVec.ofNat 64 o) 8 v → WordAt d' (pk + BitVec.ofNat 64 o) 8 v) :
    PacketLeft d' pk n' :=
  ⟨h0, hk (o := 8) (by decide) (by decide) h.2.1, hk (o := 16) (by decide) (by decide) h.2.2.1, hk (o := 24) (by decide) (by decide) h.2.2.2⟩

theorem thread_words {d d' : DataMem} {t nm : BitVec 64} {l n n' : Nat} (h : ThreadLeft d t nm l n) (h0 : WordAt d' t 8 n')
    (hk : ∀ {o v : Nat}, 8 ≤ o → o + 8 ≤ 48 → WordAt d (t + BitVec.ofNat 64 o) 8 v → WordAt d' (t + BitVec.ofNat 64 o) 8 v) :
    ThreadLeft d' t nm l n' :=
  ⟨h0, hk (o := 8) (by decide) (by decide) h.2.1, hk (o := 24) (by decide) (by decide) h.2.2.1, hk (o := 32) (by decide) (by decide) h.2.2.2⟩

/-- The word at a block's address, as its word at offset `0`. -/
theorem word0 {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d (a + BitVec.ofNat 64 0) 8 v) : WordAt d a 8 v := by
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h

variable [Host] {rt : Runtime} {S S0 k : Nat}

/-- **The drop of the start block**: 168 bytes of stack, or 48 above that of `free`. -/
theorem drop_init_spec (hp : NativeRustcX64.Placed ThreadInitDrop.code k) (hc : DropClosureSpec rt 120) (hf : FreeSpec rt S0)
    (hS : 168 ≤ S) (hS0 : 48 + S0 ≤ S) : DropInitSpec rt S := by
  rintro σ0 p t s f pk nm i l m0 ⟨h1, hdi, hg, ⟨v1, v2, v3⟩, hvc, hvo⟩
  rw [show Kraken.label! dropInitLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  obtain ⟨g1, g2, g3⟩ := got_slot h1 (show "free" ∈ runtimeSyms by simp [runtimeSyms])
  obtain ⟨vt, hvt⟩ : ∃ a, a = addrOf threadVtableLabel := ⟨_, rfl⟩
  rw [← hvt] at v1 v2 hvc hvo
  obtain ⟨take, htk⟩ : ∃ L, L = turnBlks s f pk t [(nm, l)] := ⟨_, rfl⟩
  rw [← htk] at h1 hvo g3 ⊢
  have h : Fn rt S 48 σ0 take [] [(vt, 32), (gotAddr "free", 8)] m0 :=
    { ok := h1, hF := by omega, wsA := .nil, ws := fun _ h ↦ (nomatch h), wr := fun _ h ↦ (nomatch h),
      rs := fun w hw ↦ by
        rcases List.mem_cons.1 hw with rfl | hw
        · exact ⟨hvc, Nat.zero_lt_succ _, fun i hi ↦ hvo _ (Hrk.inRange_at hvc.2.1 hi)⟩
        · obtain rfl := List.mem_singleton.1 hw
          exact ⟨g2, Nat.zero_lt_succ _, g3⟩ }
  obtain ⟨R, hR⟩ := h1.2.1
  have hB0 : Body rt σ0 take (Wr S [] m0) R m0 σ0 take m0 := Body.start h.pre hR
  have ms : (s, 24) ∈ take := by simp [htk, turnBlks]
  have mf : (f, 64) ∈ take := by simp [htk, turnBlks]
  have mp : (pk, 48) ∈ take := by simp [htk, turnBlks]
  have mt : (t, 48) ∈ take := by simp [htk, turnBlks]
  have hws : [(s, 24), (f, 64), (pk, 48), (t, 48)].Sublist take := by
    rw [htk]
    exact .cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _))))
  have hw0 := hB0.wins_of hws
  have hnf : NoWrap f 64 := (hB0.at_.2.1.2.2 _ (hB0.mem_live mf)).2.1
  have hnp : NoWrap pk 48 := (hB0.at_.2.1.2.2 _ (hB0.mem_live mp)).2.1
  have hap := hB0.apart
  have afp : Apart f 64 pk 48 := by
    rw [htk] at hap
    exact (List.pairwise_cons.1 (List.pairwise_cons.1 hap).2).1 _ (.head _)
  have aft : Apart f 64 t 48 := by
    rw [htk] at hap
    exact (List.pairwise_cons.1 (List.pairwise_cons.1 hap).2).1 _ (.tail _ (.head _))
  have apt : Apart pk 48 t 48 := by
    rw [htk] at hap
    exact (List.pairwise_cons.1 (List.pairwise_cons.1 (List.pairwise_cons.1 hap).2).2).1 _ (.head _)
  have hm0 : Match (Spawn.env 48 [] [(s, 24), (f, 64), (pk, 48), (t, 48)] [(vt, 32), (gotAddr "free", 8)] m0 (fun _ ↦ 0)
      (Host.addrOf (k + 21)).toBitVec m0) dropInitS m0 :=
    cut_match (sizes := [56, 24, 64, 48, 48, 32, 8]) (regs := [(.rsp, .ptr 0 48), (.rdi, .ptr 1 0)]) (labs := [(gotLabel "free", 6)])
      (bounds := []) (aliases := [])
      (known := [⟨1, 0, 8, .ptr 4 0⟩, ⟨1, 8, 8, .ptr 2 0⟩, ⟨1, 16, 8, .ptr 5 0⟩, ⟨4, 0, 8, .lit 2⟩, ⟨5, 0, 8, .label dropClosureLabel⟩,
        ⟨5, 8, 8, .lit 64⟩, ⟨6, 0, 8, .label "free"⟩]) (ro := [5, 6]) rfl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨(frm_top 48 m0).symm, hdi.trans (BitVec.add_zero _).symm, trivial⟩ ⟨rfl, trivial⟩ trivial
      trivial
      ⟨⟨s, t, rfl, BitVec.add_zero _, at0 hg.start.1⟩, ⟨s, f, rfl, BitVec.add_zero _, hg.start.2.1⟩,
        ⟨s, vt, rfl, BitVec.add_zero _, by rw [hvt]; exact hg.start.2.2⟩, ⟨t, 2#64, rfl, rfl, at0 hg.strong⟩, ⟨vt, _, rfl, rfl, at0 v1⟩,
        ⟨vt, 64#64, rfl, rfl, v2⟩, ⟨_, _, rfl, rfl, at0 g1⟩, trivial⟩
  refine h.step hp hB0 hw0 dInit ⟨trivial, rfl, trivial⟩ rfl hm0 [(0, 0, 48), (4, 0, 48)] ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, trivial⟩
    (by decide +kernel) ⟨fun _ hh _ _ ↦ ?_, fun st1 hh1 hB1 hs1 ↦ ?_, trivial⟩
  · -- the closure's drop function is not at the address 0
    have h6 := (and64.symm.trans (of_decide_eq_true (eq64.symm.trans hh.2.1.1))).trans (show _ = (0 : BitVec 64) from rfl)
    exact (v3 h6).elim
  obtain ⟨hm1, -, hpc1⟩ := hh1
  dsimp only at hm1 hpc1
  have hr1 : rspOf st1.data = frm 48 m0 := (hm1.regs .rsp (.ptr 0 0) rfl).trans ((ptr_frm 0).trans (BitVec.add_zero _))
  have hdi1 : reg st1.data .rdi = f := (hm1.regs .rdi (.ptr 2 0) rfl).trans (BitVec.add_zero _)
  have hsi : savesIn 48 8 (initSaves m0) := fun q hq ↦ by
    simp only [initSaves, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hsv1 : Saves 48 m0 (initSaves m0) st1.data := fun q hq ↦ by
    simp only [initSaves, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pushed (o := 8) hm1 .rbx (by decide) (by decide +kernel)
    · exact pushed (o := 16) hm1 .r12 (by decide) (by decide +kernel)
    · exact pushed (o := 24) hm1 .r14 (by decide) (by decide +kernel)
    · exact pushed (o := 32) hm1 .r15 (by decide) (by decide +kernel)
    · exact pushed (o := 40) hm1 .rbp (by decide) (by decide +kernel)
    · exact h.keep (lim := [(0, 0, 48), (4, 0, 48)]) hB0 hw0 ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, trivial⟩ hs1 rfl (Nat.le_refl 56) h.ret_word
  have kf : ∀ {o v : Nat}, (∀ i < 8, findWrite 2 (o + i) dInit.S1.mem = none) → o + 8 ≤ 64 →
      WordAt m0.dmem (f + BitVec.ofNat 64 o) 8 v → WordAt st1.data.dmem (f + BitVec.ofNat 64 o) 8 v := fun hw ho hv ↦
    word_left hm1 (r := 2) (b := f) (sz := 64) rfl ho hw hv
  have kp : ∀ {o v : Nat}, (∀ i < 8, findWrite 3 (o + i) dInit.S1.mem = none) → o + 8 ≤ 48 →
      WordAt m0.dmem (pk + BitVec.ofNat 64 o) 8 v → WordAt st1.data.dmem (pk + BitVec.ofNat 64 o) 8 v := fun hw ho hv ↦
    word_left hm1 (r := 3) (b := pk) (sz := 48) rfl ho hw hv
  have kt : ∀ {o v : Nat}, (∀ i < 8, findWrite 4 (o + i) dInit.S1.mem = none) → o + 8 ≤ 48 →
      WordAt m0.dmem (t + BitVec.ofNat 64 o) 8 v → WordAt st1.data.dmem (t + BitVec.ofNat 64 o) 8 v := fun hw ho hv ↦
    word_left hm1 (r := 4) (b := t) (sz := 48) rfl ho hw hv
  have p1 : PacketLeft st1.data.dmem pk 2 :=
    ⟨word0 (kp (by decide +kernel) (by decide) (at0 hg.pack.1)), kp (o := 8) (by decide +kernel) (by decide) hg.pack.2.1,
      kp (o := 16) (by decide +kernel) (by decide) hg.pack.2.2.1, kp (o := 24) (by decide +kernel) (by decide) hg.pack.2.2.2⟩
  have t1 : ThreadLeft st1.data.dmem t nm l 1 :=
    ⟨word0 (Hrk.word_written hm1 (r := 4) (b := t) (sz := 48) rfl (by decide) (v := .lit 1) (by decide +kernel)
        (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))),
      kt (o := 8) (by decide +kernel) (by decide) hg.weak, kt (o := 24) (by decide +kernel) (by decide) hg.name,
      kt (o := 32) (by decide +kernel) (by decide) hg.len⟩
  -- the closure
  have hok1 := h.callOk hB1 hr1 (S' := 120) (by omega) rfl (hm1.df.trans h1.1.2.1) (tk := []) (L' := take) (.refl _)
  have o1 := h.blk_out hB1 hr1 (S' := 120) (by omega) mf
  have o2 : OutOk σ0 120 st1.data pk 8 := by
    have := outOk_part (o := 0) (n := 8) (h.blk_out hB1 hr1 (S' := 120) (by omega) mp) (by decide)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have hnp8 : NoWrap pk 8 := o2.1.2.1
  have afp8 : Apart f 64 pk 8 := by
    unfold Apart at afp ⊢
    omega
  have hcl := hg.clos
  refine Eventually.bind (Spec.apply (hc σ0 pk) hpc1.1 ⟨hok1, by rw [hdi1]; exact o1, o2, by rw [hdi1]; exact afp8, by
    rw [hdi1]
    exact ⟨word0 (kf (by decide +kernel) (by decide) (at0 hcl.1)), kf (o := 16) (by decide +kernel) (by decide) hcl.2.2.1,
      kf (o := 24) (by decide +kernel) (by decide) hcl.2.2.2.1, kf (o := 56) (by decide +kernel) (by decide) hcl.2.2.2.2.2.2, p1.1⟩⟩)
    fun st2 ⟨hpc2, hr2, e2, hw2⟩ ↦ ?_
  rw [hdi1] at e2
  have hG2 : ∀ q, InBlks [(f, 64), (pk, 8)] q → InBlks take q := by
    rintro q ⟨b, hb, hq⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, mf, hq⟩
    · obtain rfl := List.mem_singleton.1 hb
      exact ⟨_, mp, Nat.lt_trans hq (show 8 < 48 by decide)⟩
  have hB2 : Body rt σ0 take (Wr S [] m0) R m0 σ0 take st2.data := h.back hB1 e2 hr1 (by omega) (.refl _) fun q hq ↦ .inr (hG2 q hq)
  have hsv2 := h.saves_call hB1 e2 hr1 (by omega) (L' := take) (.refl _) (fun q hq hs ↦ h.scr_zone hs (hB0.zone _ (hG2 q hq))) hsi hsv1
  have hsr2 : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r := e2.post.1.1
  have p2 : PacketLeft st2.data.dmem pk 1 := packet_words p1 hw2 fun {o v} h8 ho hv ↦
    h.call_blk hB1 e2 hr1 (by omega) (L' := take) (.refl _) mp ho (by
      rintro q ⟨b, hb, hq⟩ hr
      obtain ⟨i, hi, rfl⟩ := Hrk.inRange_off hr
      rcases List.mem_cons.1 hb with rfl | hb
      · exact Hrk.not_inRange_of_apart hnf hnp afp hq (part_in hnp ho hi)
      · obtain rfl := List.mem_singleton.1 hb
        have hn : pk.toNat + 48 ≤ 2 ^ 64 := hnp
        rw [Sym.inRange_iff hnp8, NativeRustcX64.Sym.addr_add, ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)] at hq
        omega) hv
  have offt : ∀ q, InBlks [(f, 64), (pk, 8)] q → ¬ InRange t 48 q := by
    rintro q ⟨b, hb, hq⟩
    have hnt : NoWrap t 48 := (hB0.at_.2.1.2.2 _ (hB0.mem_live mt)).2.1
    rcases List.mem_cons.1 hb with rfl | hb
    · exact Hrk.not_inRange_of_apart hnf hnt aft hq
    · obtain rfl := List.mem_singleton.1 hb
      exact Hrk.not_inRange_of_apart hnp hnt apt (Nat.lt_trans hq (show 8 < 48 by decide))
  have hnt : NoWrap t 48 := (hB0.at_.2.1.2.2 _ (hB0.mem_live mt)).2.1
  have ct2 : ∀ {o v : Nat}, o + 8 ≤ 48 → WordAt st1.data.dmem (t + BitVec.ofNat 64 o) 8 v →
      WordAt st2.data.dmem (t + BitVec.ofNat 64 o) 8 v := fun {o v} ho hv ↦
    h.call_blk hB1 e2 hr1 (by omega) (L' := take) (.refl _) mt ho (fun q hq hr ↦ by
      obtain ⟨i, hi, rfl⟩ := Hrk.inRange_off hr
      exact offt _ hq (part_in hnt ho hi)) hv
  have t2 : ThreadLeft st2.data.dmem t nm l 1 := thread_words t1 (word0 (ct2 (by decide) (at0 t1.1))) fun _ ho hv ↦ ct2 ho hv
  -- the closure's block
  have rs1 : (vt, 32) ∈ [(vt, 32), (gotAddr "free", 8)] := .head _
  have rs2 : (gotAddr "free", 8) ∈ [(vt, 32), (gotAddr "free", 8)] := .tail _ (.head _)
  have hm2 : Match (Spawn.env 48 [] [(s, 24), (f, 64), (pk, 48), (t, 48)] [(vt, 32), (gotAddr "free", 8)] m0 (fun _ ↦ 0)
      (Host.addrOf (k + 26)).toBitVec st2.data) dropInitClosS st2.data :=
    cut_match (sizes := [56, 24, 64, 48, 48, 32, 8]) (regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, .ptr 2 0), (.r12, .ptr 5 0)])
      (labs := [(gotLabel "free", 6)]) (bounds := []) (aliases := []) (known := [⟨5, 8, 8, .lit 64⟩, ⟨6, 0, 8, .label "free"⟩])
      (ro := [5, 6]) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
      ⟨(hr2.trans (congrArg (· + 8#64) hr1)).trans (ptr_frm 8).symm, (hsr2 .rbx rfl).trans (hm1.regs .rbx (.ptr 1 0) rfl),
        (hsr2 .r14 rfl).trans (hm1.regs .r14 (.ptr 2 0) rfl), (hsr2 .r12 rfl).trans (hm1.regs .r12 (.ptr 5 0) rfl), trivial⟩
      ⟨rfl, trivial⟩ trivial trivial
      ⟨⟨vt, 64#64, rfl, rfl, h.rs_word hB2 rs1 (o := 8) (show 16 ≤ 32 by decide) v2⟩,
        ⟨_, _, rfl, rfl, h.rs_word hB2 rs2 (o := 0) (Nat.le_refl 8) (at0 g1)⟩, trivial⟩
  refine h.step hp hB2 (hB2.wins_of hws) dInitC ⟨rfl, trivial⟩ (hpc2.trans hpc1.2) hm2 [(0, 0, 8)] ⟨⟨_, rfl, rfl⟩, trivial⟩
    (by decide +kernel) ⟨fun st3 hh3 hB3 hs3 ↦ ?_, trivial⟩
  obtain ⟨hm3, -, hpc3⟩ := hh3
  dsimp only at hm3 hpc3
  have hr3 : rspOf st3.data = frm 48 m0 := (hm3.regs .rsp (.ptr 0 0) rfl).trans ((ptr_frm 0).trans (BitVec.add_zero _))
  have hdi3 : reg st3.data .rdi = f := (hm3.regs .rdi (.ptr 2 0) rfl).trans (BitVec.add_zero _)
  have hsv3 := h.saves_walk (lim := [(0, 0, 8)]) hB2 (hB2.wins_of hws) ⟨⟨_, rfl, rfl⟩, trivial⟩ hs3 rfl hsi hsv2
  have p3 : PacketLeft st3.data.dmem pk 1 := packet_words p2
    (word0 (word_left hm3 (r := 3) (b := pk) (sz := 48) rfl (by decide) (by decide +kernel) (at0 p2.1))) fun {o v} _ ho hv ↦
      word_left hm3 (r := 3) (b := pk) (sz := 48) rfl ho (fun _ _ ↦ rfl) hv
  have t3 : ThreadLeft st3.data.dmem t nm l 1 := thread_words t2
    (word0 (word_left hm3 (r := 4) (b := t) (sz := 48) rfl (by decide) (by decide +kernel) (at0 t2.1))) fun {o v} _ ho hv ↦
      word_left hm3 (r := 4) (b := t) (sz := 48) rfl ho (fun _ _ ↦ rfl) hv
  have hL3 : take.Perm ([(f, 64)] ++ [(s, 24), (pk, 48), (t, 48), (nm, l)]) := by
    rw [htk]
    exact .swap _ _ _
  refine Eventually.bind (free_apply hf hpc3.1 (h.callOk hB3 hr3 (S' := S0) (by omega) rfl (hm3.df.trans e2.df) hL3) hdi3)
    fun st4 ⟨hpc4, hr4, σ4, e4⟩ ↦ ?_
  have hB4 : Body rt σ0 take (Wr S [] m0) R m0 σ4 [(s, 24), (pk, 48), (t, 48), (nm, l)] st4.data :=
    h.back hB3 e4 hr3 (by omega) hL3 fun _ h ↦ h.elim
  have hsv4 := h.saves_call hB3 e4 hr3 (by omega) hL3 (fun _ h ↦ h.elim) hsi hsv3
  have hsr4 : ∀ r, calleeSaved r = true → reg st4.data r = reg st3.data r := e4.post.1.1
  have c4 : ∀ {a : BitVec 64} {o v : Nat}, (a, 48) ∈ [(s, 24), (pk, 48), (t, 48), (nm, l)] → o + 8 ≤ 48 →
      WordAt st3.data.dmem (a + BitVec.ofNat 64 o) 8 v → WordAt st4.data.dmem (a + BitVec.ofNat 64 o) 8 v := fun hb ho hv ↦
    h.call_blk hB3 e4 hr3 (by omega) hL3 hb ho (fun _ h ↦ h.elim) hv
  have p4 : PacketLeft st4.data.dmem pk 1 := packet_words p3 (word0 (c4 (by simp) (by decide) (at0 p3.1))) fun _ ho hv ↦ c4 (by simp) ho hv
  have t4 : ThreadLeft st4.data.dmem t nm l 1 := thread_words t3 (word0 (c4 (by simp) (by decide) (at0 t3.1))) fun _ ho hv ↦ c4 (by simp) ho hv
  -- the start block
  have hws4 : [(s, 24), (pk, 48), (t, 48)].Sublist [(s, 24), (pk, 48), (t, 48), (nm, l)] :=
    .cons_cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _)))
  have hm4 : Match (Spawn.env 48 [] [(s, 24), (pk, 48), (t, 48)] [(vt, 32), (gotAddr "free", 8)] m0 (fun _ ↦ 0) 0 st4.data)
      dropInitFreeS st4.data :=
    cut_match (sizes := [56, 24, 48, 48, 32, 8]) (regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]) (labs := [(gotLabel "free", 5)])
      (bounds := []) (aliases := []) (known := [⟨5, 0, 8, .label "free"⟩]) (ro := [4, 5]) rfl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
      ⟨(hr4.trans (congrArg (· + 8#64) hr3)).trans (ptr_frm 8).symm, (hsr4 .rbx rfl).trans (hm3.regs .rbx (.ptr 1 0) rfl), trivial⟩
      ⟨rfl, trivial⟩ trivial trivial ⟨⟨_, _, rfl, rfl, h.rs_word hB4 rs2 (o := 0) (Nat.le_refl 8) (at0 g1)⟩, trivial⟩
  refine h.step hp hB4 (hB4.wins_of hws4) dInitF ⟨trivial, trivial⟩ (hpc4.trans hpc3.2) hm4 [(0, 0, 8)] ⟨⟨_, rfl, rfl⟩, trivial⟩
    (by decide +kernel) ⟨fun st5 hh5 hB5 hs5 ↦ ?_, trivial⟩
  obtain ⟨hm5, -, hpc5⟩ := hh5
  dsimp only at hm5 hpc5
  have hr5 : rspOf st5.data = rspOf m0 := (hm5.regs .rsp (.ptr 0 48) rfl).trans ((ptr_frm 48).trans (frm_top 48 m0))
  have hdi5 : reg st5.data .rdi = s := (hm5.regs .rdi (.ptr 1 0) rfl).trans (BitVec.add_zero _)
  have hrt := h.saves_walk (lim := [(0, 0, 8)]) hB4 (hB4.wins_of hws4) ⟨⟨_, rfl, rfl⟩, trivial⟩ hs5 rfl hsi hsv4
    (48, (retOf m0).toBitVec) (by simp [initSaves])
  rw [frm_top] at hrt
  have p5 : PacketLeft st5.data.dmem pk 1 := packet_words p4
    (word0 (word_left hm5 (r := 2) (b := pk) (sz := 48) rfl (by decide) (fun _ _ ↦ rfl) (at0 p4.1))) fun {o v} _ ho hv ↦
      word_left hm5 (r := 2) (b := pk) (sz := 48) rfl ho (fun _ _ ↦ rfl) hv
  have t5 : ThreadLeft st5.data.dmem t nm l 1 := thread_words t4
    (word0 (word_left hm5 (r := 3) (b := t) (sz := 48) rfl (by decide) (fun _ _ ↦ rfl) (at0 t4.1))) fun {o v} _ ho hv ↦
      word_left hm5 (r := 3) (b := t) (sz := 48) rfl ho (fun _ _ ↦ rfl) hv
  have hL5 : [(s, 24), (pk, 48), (t, 48), (nm, l)].Perm ([(s, 24)] ++ [(pk, 48), (t, 48), (nm, l)]) := .refl _
  refine (free_apply hf hpc5 (h.tailOk hB5 hr5 (by omega) (hm5.df.trans e4.df) hL5) hdi5).mono fun st6 ⟨hpc6, hr6, σ6, e6⟩ ↦ ?_
  have hB6 : Body rt σ0 take (Wr S [] m0) R m0 σ6 [(pk, 48), (t, 48), (nm, l)] st6.data :=
    h.tail_back hB5 e6 hr5 (by omega) hL5 fun _ h ↦ h.elim
  have c6 : ∀ {a : BitVec 64} {o v : Nat}, (a, 48) ∈ [(pk, 48), (t, 48), (nm, l)] → o + 8 ≤ 48 →
      WordAt st5.data.dmem (a + BitVec.ofNat 64 o) 8 v → WordAt st6.data.dmem (a + BitVec.ofNat 64 o) 8 v := fun hb ho hv ↦
    h.call_blk (j := 0) hB5 e6 (hr5.trans (BitVec.sub_zero _).symm) (by omega) hL5 hb ho (fun _ h ↦ h.elim) hv
  have p6 : PacketLeft st6.data.dmem pk 1 := packet_words p5 (word0 (c6 (by simp) (by decide) (at0 p5.1))) fun _ ho hv ↦ c6 (by simp) ho hv
  have t6 : ThreadLeft st6.data.dmem t nm l 1 := thread_words t5 (word0 (c6 (by simp) (by decide) (at0 t5.1))) fun _ ho hv ↦ c6 (by simp) ho hv
  refine ⟨hpc6.trans (tail_ret hr5 hrt), hr6.trans (congrArg (· + 8#64) hr5), ⟨σ6, h.eff hB6 hR (.refl _)
    (fun p hp ↦ absurd hp not_inBlks_nil) (fun r hr ↦ (e6.post.1.1 r hr).trans ?_) e6.df⟩, p6, t6⟩
  have ld : ∀ q ∈ initSaves m0, (Sym.load 0 q.1 8).eval (Spawn.env 48 [] [(s, 24), (pk, 48), (t, 48)] [(vt, 32), (gotAddr "free", 8)] m0
      (fun _ ↦ 0) 0 st4.data) = q.2 := fun q hq ↦ load_frm rfl (hsv4 q hq)
  cases r <;> first
    | (cases hr; done)
    | exact (hm5.regs .rbx (.load 0 8 8) rfl).trans (ld (8, reg m0 .rbx) (by simp [initSaves]))
    | exact (hm5.regs .r12 (.load 0 16 8) rfl).trans (ld (16, reg m0 .r12) (by simp [initSaves]))
    | exact (hm5.regs .r14 (.load 0 24 8) rfl).trans (ld (24, reg m0 .r14) (by simp [initSaves]))
    | exact (hm5.regs .r15 (.load 0 32 8) rfl).trans (ld (32, reg m0 .r15) (by simp [initSaves]))
    | exact (hm5.regs .rbp (.load 0 40 8) rfl).trans (ld (40, reg m0 .rbp) (by simp [initSaves]))
    | exact (hm5.regs .r13 (.reg .r13) rfl).trans ((hsr4 .r13 rfl).trans ((hm3.regs .r13 (.reg .r13) rfl).trans
        ((hsr2 .r13 rfl).trans (hm1.regs .r13 (.reg .r13) rfl))))

/-- **The code that drops what a refused thread leaves** is in the program: the three drop functions that the closure calls, and what they call. -/
structure DropsPlaced [Host] : Prop where
  init : ∃ k, NativeRustcX64.Placed ThreadInitDrop.code k
  thread : ∃ k, NativeRustcX64.Placed ThreadInnerDropSlow.code k
  packet : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Std.ArcDropSlow.code k
  value : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Std.LifecyclePacket.code k
  closure : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure1.code k
  child : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Std.SpawnhookChildSpawnHooks.code k
  vec : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Std.VecVec.code k
  hooks : ∃ k, NativeRustcX64.Placed SpawnHooksDrop.code k

/-- **The drop functions of a refused thread meet their contracts**, from `free`, which takes `S0` bytes of stack. -/
theorem refusedDrops (h : DropsPlaced) (hf : FreeSpec rt S0) (hS : 168 ≤ S) (hS0 : 48 + S0 ≤ S) : RefusedDrops rt S := by
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, ⟨_, h4⟩, ⟨_, h5⟩, ⟨_, h6⟩, ⟨_, h7⟩, ⟨_, h8⟩⟩ := h
  exact { init := drop_init_spec h1 (drop_closure_spec h5 (HooksEmpty.child_hooks_spec h6 (HooksDrop.hooks_drop_spec h8 (Nat.le_refl _))
            (HooksEmpty.empty_vec_spec h7 (Nat.le_refl _)) (Nat.le_refl _)) (Nat.le_refl _)) hf hS hS0
          packet := drop_packet_spec h3 (drop_value_spec h4 (Nat.le_refl _)) hf (by omega) (by omega)
          thread := drop_thread_spec h2 hf (by omega) }

end

#guard_axioms drop_init_spec
#guard_axioms refusedDrops

end ProverAsm.Runtime.X64.PoolInit
