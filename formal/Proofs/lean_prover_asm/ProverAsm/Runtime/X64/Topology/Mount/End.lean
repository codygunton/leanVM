module

public import ProverAsm.Runtime.X64.Topology.Mount.Keep
public import ProverAsm.Runtime.X64.Topology.Mount.Walks
public import ProverAsm.Runtime.X64.Topology.PerfCores.IoErr
public import ProverAsm.Runtime.X64.CallRule
import all ProverAsm.Runtime.X64.Topology.Mount.Walks
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `find_mountpoint`: its ends

`Res`: the result is written. From `733`, `736`, `750` the code frees its buffers, closes the file and returns
(`end733`, `end736`, `end750`); `end727` and `end743` write "none" first; `end95` is the return before the file is open.
-/

namespace ProverAsm.Runtime.Topo.Mount

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet ProverAsm.Runtime.Topo.PerfCores
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)
open ProverX64V3Clmul.Runtime.FindMountpoint (code jumpTargets)

@[expose] public section

/-- **The result is written**, `gv` its block. -/
def Res (m0 : MachineData) (gv : List Blk) (d : DataMem) : Prop :=
  (gv = [] ∧ WordAt d (reg m0 .rdi) 8 (2 ^ 64 - 2)) ∨
    ∃ q n i j, gv = [(q, n)] ∧ n < 2 ^ 64 - 2 ∧ VecAt d (reg m0 .rdi) q n n ∧ PathBack.PathOrd d q n ∧ i ≤ j ∧
      j ≤ (reg m0 .rdx).toNat ∧ WordAt d (reg m0 .rdi + 24#64) 8 (reg m0 .rsi + BitVec.ofNat 64 i).toNat ∧
      WordAt d (reg m0 .rdi + 32#64) 8 (j - i)

/-- **What every part of the proof is given.** -/
structure Cx [Host] {rt : Runtime} (Rt : Retries rt) (M : MountInfo rt) (S S0 k : Nat) (σ0 : RtState)
    (tb e : BitVec 64) (R : List Blk) (m0 : MachineData) : Prop where
  he : Ent rt S σ0 tb m0
  hR : σ0.live.Perm ([] ++ R)
  hS : fsz + S0 ≤ S
  h24 : 24 ≤ S0
  hp : NativeRustcX64.Placed code k
  hD : MountDeps Rt M S0 tb e

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {tb : BitVec 64} {m0 : MachineData} {gv : List Blk}

omit [Kraken.Labels] in
/-- The result stays if its bytes stay. -/
theorem Res.keep {d d' : DataMem} (h : Res m0 gv d) (hw : NoWrap (reg m0 .rdi) 40)
    (h1 : ∀ p, InRange (reg m0 .rdi) 40 p → d'.get? p = d.get? p)
    (hb : ∀ b ∈ gv, NoWrap b.1 b.2) (h2 : ∀ b ∈ gv, ∀ p, InRange b.1 b.2 p → d'.get? p = d.get? p) :
    Res m0 gv d' := by
  have hwd : ∀ (o n v : Nat), o + n ≤ 40 → WordAt d (reg m0 .rdi + BitVec.ofNat 64 o) n v →
      WordAt d' (reg m0 .rdi + BitVec.ofNat 64 o) n v := fun o n v ho hv ↦ hv.of_agree fun i hi ↦ by
    rw [addr_add]
    exact h1 _ (Hrk.inRange_at hw (by omega))
  have hw0 : ∀ (v : Nat), WordAt d (reg m0 .rdi) 8 v → WordAt d' (reg m0 .rdi) 8 v := fun v hv ↦
    hv.of_agree fun i hi ↦ h1 _ (Hrk.inRange_at hw (by omega))
  rcases h with ⟨rfl, h⟩ | ⟨q, n, i, j, rfl, hn, ⟨v1, v2, v3, v4⟩, ⟨a, ha, ho1, ho2⟩, h3, h4, h5, h6⟩
  · exact .inl ⟨rfl, hw0 _ h⟩
  · refine .inr ⟨q, n, i, j, rfl, hn, ⟨hw0 _ v1, hwd 8 8 _ (by decide) v2, hwd 16 8 _ (by decide) v3, v4⟩,
      ⟨a, ha, ?_⟩, h3, h4, hwd 24 8 _ (by decide) h5, hwd 32 8 _ (by decide) h6⟩
    have hs := h2 (q, n) (List.mem_singleton_self _) _
      (Hrk.inRange_at (hb _ (List.mem_singleton_self _)) (show a < n from ha))
    unfold PathBack.bt at ho1 ho2 ⊢
    rw [show d'.get? (q + BitVec.ofNat 64 a) = d.get? (q + BitVec.ofNat 64 a) from hs]
    exact ⟨ho1, ho2⟩

theorem Ent.out_range (he : Ent rt S σ0 tb m0) {p : BitVec 64} (hp : InRange (reg m0 .rdi) 40 p) : ¬ scratchRet m0 S
    p :=
  (off_zone he.out.1.1 hp).2.2

end

section
variable [Host] {rt : Runtime} {Rt : Retries rt} {M : MountInfo rt} {S S0 k j : Nat} {σ0 σ σ' : RtState}
  {tb e : BitVec 64} {R L L' gv : List Blk} {m0 : MachineData} {ex : List (Nat × BitVec 64)} {st st2 : MachineState}

theorem Cx.hS' (c : Cx Rt M S S0 k σ0 tb e R m0) : fsz ≤ S := Nat.le_trans (Nat.le_add_right _ _) c.hS

/-- The result through a walk on the frame. -/
theorem Res.leaf {m : MachineData} {env : Env} {lf : Leaf} (h : Res m0 gv m.dmem) (he : Ent rt S σ0 tb m0)
    (l : FmLeaf rt S σ0 R m0 σ L ex m [] env k lf st) (hg : ∀ b ∈ gv, b ∈ L) : Res m0 gv st.data.dmem :=
  h.keep he.out.1.1.2.1 (fun _ hp ↦ l.off _ (he.out_range hp) fun _ h ↦ nomatch h)
    (fun b hb ↦ (l.body.at_.2.1.2.2 b (l.body.mem_live (hg b hb))).2.1)
    fun b hb _ hp ↦ l.zone _ (l.body.zone _ ⟨b, hg b hb, hp⟩)

/-- The result through a call that writes nothing of the function's. -/
theorem Res.call {S' : Nat} {tk gv' : List Blk} (h : Res m0 gv st.data.dmem) (he : Ent rt S σ0 tb m0)
    (hS : fsz + S' ≤ S) (hF : Fm rt S σ0 R m0 0 σ L ex st.data) (ef : Eff rt S' σ σ' NoG tk gv' st.data st2.data)
    (hL : L.Perm (tk ++ L')) (hg : ∀ b ∈ gv, b ∈ L') : Res m0 gv st2.data.dmem :=
  h.keep he.out.1.1.2.1 (fun _ hp ↦ hF.call_caller he hS ef hL he.out.1.1 hp id)
    (fun b hb ↦ (hF.body.at_.2.1.2.2 b (hF.body.mem_live (hL.mem_iff.mpr (List.mem_append_right _ (hg b hb))))).2.1)
    fun b hb _ hp ↦ hF.call_keeps he hS ef hL (hg b hb) hp id

/-- **`free`** of one of the function's blocks. -/
theorem Fm.free (h : Fm rt S σ0 R m0 0 σ L ex st.data) (c : Cx Rt M S S0 k σ0 tb e R m0)
    (hpc : st.pc = Kraken.label! "free" ∧ retOf st.data = Host.addrOf (k + j)) {p : BitVec 64}
    {n : Nat} (hdi : reg st.data .rdi = p) (hL : L.Perm ([(p, n)] ++ L')) (hks : keptOk ex = true) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σ', Bk rt S k σ0 R m0 ex j NoG L' st.data σ' L' st' ∧
      ∀ gv, Res m0 gv st.data.dmem → (∀ b ∈ gv, b ∈ L') → Res m0 gv st'.data.dmem) st := by
  have hm : (p, n) ∈ L := hL.mem_iff.mpr (List.mem_append_left _ (List.mem_singleton_self _))
  have hl := h.body.at_.2.1.2.2 _ (h.body.mem_live hm)
  refine (Spec.apply (c.hD.free σ n) hpc.1 ⟨⟨(h.callPre c.he c.hS).1, .inr ⟨by rw [hdi]; exact h.body.mem_live hm,
    by rw [hdi]; exact hl.1,
    by rw [hdi]; exact ⟨hl.2.1, fun i hi ↦ ((h.body.blk c.he.pre no_blk h.fr.rsp0 c.hS hm).2.2 i hi).2⟩⟩⟩, (by call_rule h.fr.df)⟩).mono fun st' ⟨h1, h2, h3, h4⟩ ↦ ?_
  obtain ⟨σ', ef⟩ := Eff.of_free h3 (by rw [hdi]; exact hl.2.2.1) h4
  rw [hdi] at ef
  exact ⟨σ', h.ret0 c.he c.hS hpc.2 h1 h2 ef hL hks, fun gv hr hg ↦ hr.call c.he c.hS h ef hL hg⟩

omit [Host] in
theorem saved_all (r : Reg64) (h : calleeSaved r = true) : r ∈ ([] : List Reg64) ∨ r ∈ pu.map (·.1) := by
  cases r <;> first
    | (cases h; done)
    | simp [pu]

/-- The function's return from a state with its result. -/
theorem goal_of (c : Cx Rt M S S0 k σ0 tb e R m0) (hB : Body rt σ0 [] (WrF S m0) R m0 σ gv st.data)
    (hr : Res m0 gv st.data.dmem) (h1 : st.pc = retOf m0) (h2 : rspOf st.data = rspOf m0 + 8#64)
    (h3 : ∀ r, calleeSaved r = true → st.data.regs.get64 r = m0.regs.get64 r) (h4 : st.data.df = false) :
    Goal rt S σ0 m0 st := by
  refine .inl ⟨h1, h2, σ, ?_⟩
  have ef : ∀ g, gv.Perm g → Eff rt S σ0 σ (FindMountG m0) [] g m0 st.data := fun g hg ↦
    hB.eff c.hR hg (fun _ h ↦ h) h3 h4
  rcases hr with ⟨rfl, hr⟩ | ⟨q, n, i, j, rfl, hn, hr⟩
  · exact .inl ⟨ef [] (List.Perm.refl _), hr⟩
  · refine .inr ⟨q, n, i, j, ef _ ?_, hn, hr⟩
    have h0 := (hB.at_.2.1.2.2 (q, n) (hB.mem_live (List.mem_singleton_self _))).2.2.2.2.1
    rw [bufBlk, ite_eq_right (by simp only at h0; omega)]

/-- **From `742`**: the return. -/
theorem end742 (c : Cx Rt M S S0 k σ0 tb e R m0) (h : Fm rt S σ0 R m0 8 σ gv ex st.data)
    (hr : Res m0 gv st.data.dmem) (hpc : st.pc = Host.addrOf (k + 742)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  refine Fm.step0 (ex' := []) (j := 0) c.hp w742 c.he c.hS' h hpc rfl [] (by decide +kernel) rfl
    (fun _ h ↦ nomatch h) rfl ⟨fun st1 l ↦ ?_, trivial⟩
  obtain ⟨g1, g2, g3, g4⟩ := h.fr.back l.hm rfl (by decide +kernel) rfl saved_all l.pc
  exact .done _ (goal_of c l.body (hr.leaf c.he l fun _ h ↦ h) g1 g2 g3 g4)

/-- **From `740`**: the file is closed. -/
theorem end740 (c : Cx Rt M S S0 k σ0 tb e R m0) (h : Fm rt S σ0 R m0 8 σ gv ex st.data)
    (hr : Res m0 gv st.data.dmem) (hpc : st.pc = Host.addrOf (k + 740)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hcl : "close" ∈ topoLibcSyms := by decide +kernel
  refine Fm.stepS (ex' := []) (j := 742) c.hp w740 c.he c.hS' h
    ⟨c.he.img_win h.body.kept (slot_img hcl) (Nat.succ_pos 7), c.he.libc_word h.body hcl⟩ hpc rfl [(0, 0, 8)]
    (by decide +kernel) rfl (fun _ h ↦ nomatch h) rfl ⟨fun st1 l ↦ ?_, trivial⟩
  have h1 := l.fm 0 rfl rfl
  refine Eventually.bind (Spec.apply (c.hD.close σ) l.pc.1 (h1.callPre c.he c.hS)) fun st2 ⟨p1, p2, hq⟩ ↦ ?_
  obtain ⟨σ', ef⟩ := once_eff hq
  have b := h1.ret0 c.he c.hS l.pc.2 p1 p2 ef (List.Perm.refl _) rfl
  exact end742 c b.fm ((hr.leaf c.he l fun _ h ↦ h).call c.he c.hS h1 ef (List.Perm.refl _) fun _ h ↦ h) b.pc

/-- **From `736`**: the read buffer, at RBX, is freed. -/
theorem end736 (c : Cx Rt M S S0 k σ0 tb e R m0) {B : BitVec 64} (h : Fm rt S σ0 R m0 8 σ L ex st.data)
    (hL : L.Perm ([(B, 8192)] ++ gv)) (hbx : reg st.data .rbx = B) (hr : Res m0 gv st.data.dmem)
    (hpc : st.pc = Host.addrOf (k + 736)) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hg : ∀ b ∈ gv, b ∈ L := fun b hb ↦ hL.mem_iff.mpr (List.mem_append_right _ hb)
  refine Fm.stepS (ex' := []) (j := 740) c.hp w736 c.he c.hS' h (h.rt_slot c.he (by simp [runtimeSyms])) hpc rfl
    [(0, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ nomatch h) rfl ⟨fun st1 l ↦ ?_, trivial⟩
  refine Eventually.bind ((l.fm 0 rfl rfl).free c l.pc ((l.hm.regs .rdi _ rfl).trans hbx) hL rfl)
    fun st2 ⟨σ', b, hk⟩ ↦ ?_
  exact end740 c b.fm (hk gv (hr.leaf c.he l hg) fun _ h ↦ h) b.pc

/-- **From `750`**: the same, its address in the frame. -/
theorem end750 (c : Cx Rt M S S0 k σ0 tb e R m0) {B : BitVec 64} (h : Fm rt S σ0 R m0 8 σ L [(528, B)] st.data)
    (hL : L.Perm ([(B, 8192)] ++ gv)) (hr : Res m0 gv st.data.dmem) (hpc : st.pc = Host.addrOf (k + 750)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hg : ∀ b ∈ gv, b ∈ L := fun b hb ↦ hL.mem_iff.mpr (List.mem_append_right _ hb)
  refine Fm.stepS (ex' := []) (j := 740) c.hp w750 c.he c.hS' h (h.rt_slot c.he (by simp [runtimeSyms])) hpc rfl
    [(0, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ nomatch h) rfl ⟨fun st1 l ↦ ?_, trivial⟩
  refine Eventually.bind ((l.fm 0 rfl rfl).free c l.pc ((l.hm.regs .rdi _ rfl).trans (h.fr.load (by simp))) hL rfl)
    fun st2 ⟨σ', b, hk⟩ ↦ ?_
  exact end740 c b.fm (hk gv (hr.leaf c.he l hg) fun _ h ↦ h) b.pc

/-- **From `733`**: the line's buffer is freed, then the read buffer. -/
theorem end733 (c : Cx Rt M S S0 k σ0 tb e R m0) {B p : BitVec 64} {cap : Nat}
    (h : Fm rt S σ0 R m0 8 σ L [(512, p)] st.data) (hL : L.Perm ([(p, cap)] ++ ([(B, 8192)] ++ gv)))
    (hbx : reg st.data .rbx = B) (hr : Res m0 gv st.data.dmem) (hpc : st.pc = Host.addrOf (k + 733)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hg' : ∀ b ∈ gv, b ∈ [(B, 8192)] ++ gv := fun b hb ↦ List.mem_append_right _ hb
  have hg : ∀ b ∈ gv, b ∈ L := fun b hb ↦ hL.mem_iff.mpr (List.mem_append_right _ (hg' b hb))
  refine Fm.stepS (ex' := []) (j := 736) c.hp w733 c.he c.hS' h (h.rt_slot c.he (by simp [runtimeSyms])) hpc rfl
    [(0, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ nomatch h) rfl ⟨fun st1 l ↦ ?_, trivial⟩
  refine Eventually.bind ((l.fm 0 rfl rfl).free c l.pc ((l.hm.regs .rdi _ rfl).trans (h.fr.load (by simp))) hL rfl)
    fun st2 ⟨σ', b, hk⟩ ↦ ?_
  exact end736 c b.fm (List.Perm.refl _) ((b.sv .rbx rfl).trans ((l.hm.regs .rbx _ rfl).trans hbx))
    (hk gv (hr.leaf c.he l hg) hg') b.pc

/-! ## Writing the result -/

/-- The result's 40 bytes, as a range that a walk writes. -/
theorem Ent.out_win (he : Ent rt S σ0 tb m0) {m : MachineData} (hk : KeptOff (Zone σ0 [] m0) m0.dmem m.dmem) :
    Win S m0 m (reg m0 .rdi, 40) := caller_nil hk he.out.1.1 (Nat.succ_pos 39)

theorem Ent.out_in {p : BitVec 64} (hp : InRange (reg m0 .rdi) 40 p) : WrF S m0 p := .inr (.inl hp)

/-- A word that a leaf wrote to the result. -/
theorem FmLeaf.out {m : MachineData} {Rs : List Blk} {ret : BitVec 64} {lf : Leaf}
    (h : FmLeaf rt S σ0 R m0 σ L ex m [(reg m0 .rdi, 40)] (fenv m0 [(reg m0 .rdi, 40)] Rs m ret) k lf st) (o : Nat)
    (v : Sym) {x : BitVec 64} (ho : o + 8 ≤ 40)
    (hw : ((List.range 8).all fun i ↦ decide (findWrite 1 (o + i) lf.S.mem = some (v, i))) = true)
    (hv : v.eval (fenv m0 [(reg m0 .rdi, 40)] Rs m ret) = x) :
    WordAt st.data.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8 x.toNat := by
  have h1 := word_written h.hm (r := 1) (o := o) (n := 8) (b := reg m0 .rdi) (sz := 40) rfl ho (v := v)
    (fun i hi ↦ of_decide_eq_true (List.all_eq_true.mp hw i (List.mem_range.mpr hi)))
    (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  rwa [hv] at h1

/-- "None" is written. -/
theorem FmLeaf.none {m : MachineData} {Rs : List Blk} {ret : BitVec 64} {lf : Leaf}
    (h : FmLeaf rt S σ0 R m0 σ L ex m [(reg m0 .rdi, 40)] (fenv m0 [(reg m0 .rdi, 40)] Rs m ret) k lf st)
    (hw : ((List.range 8).all fun i ↦ decide (findWrite 1 (0 + i) lf.S.mem = some (.lit 18446744073709551614, i))) =
        true) :
    Res m0 [] st.data.dmem := by
  have h1 := h.out 0 (.lit 18446744073709551614) (x := BitVec.ofNat 64 18446744073709551614) (by decide) hw rfl
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, nlit (by decide)] at h1
  exact .inl ⟨rfl, h1⟩

/-- A buffer with a capacity is not tested as empty. -/
theorem cap_ne' {w : W} (hw : w.Ok) (hlt : w.cap < 2 ^ 63) {env : Env}
    (h : (Sym.load 0 504 8).eval env = BitVec.ofNat 64 w.cap) :
    (SBool.cmp .eq .W64 (.load 0 504 8) (.lit 0)).eval env = false := by
  rw [eq64, h]
  exact decide_eq_false fun h0 ↦ by
    have := ofNat_inj' h0 (by omega) (by decide)
    have := hw.cap
    omega

theorem cap_ne {w : W} (hw : w.Ok) {ex : List (Nat × BitVec 64)} {m : MachineData} {Ws Rs : List Blk} {ret : BitVec 64}
    (h : Fm rt S σ0 R m0 8 σ w.L (ex ++ core m0 w) m) :
    (SBool.cmp .eq .W64 (.load 0 504 8) (.lit 0)).eval (fenv m0 Ws Rs m ret) = false :=
  cap_ne' hw (h.blk_lt An.memP).1 (h.fr.load (by simp))

/-- **From `727`**: none. -/
theorem end727 (c : Cx Rt M S S0 k σ0 tb e R m0) {w : W} (hw : w.Ok)
    (h : Fm rt S σ0 R m0 8 σ w.L (ex ++ core m0 w) st.data) (hpc : st.pc = Host.addrOf (k + 727)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  refine Fm.step (ex' := [(512, w.p)]) (j := 0) c.hp w727 c.he c.hS' h [(reg m0 .rdi, 40)] [] hpc rfl rfl
    ⟨rfl, rfl, trivial⟩ (fun r hr ↦ by
      rw [List.append_nil, List.mem_singleton] at hr
      subst hr
      exact c.he.out_win h.body.kept) (List.pairwise_singleton _ _) (fun _ _ _ h ↦ nomatch h) trivial trivial
    (fun _ h ↦ nomatch h) ⟨alias0 (h.fr.load (x := reg m0 .rdi) (by simp)), trivial⟩ [(1, 0, 8)] (by decide +kernel)
        rfl (by simp) rfl
    (fun r hr p hp ↦ by
      rw [List.mem_singleton] at hr
      subst hr
      exact Ent.out_in hp) ⟨fun st1 l ↦ ?_, fun st1 l ↦ ?_, trivial⟩
  · exact absurd l.hc.1 (Bool.eq_false_iff.mp (cap_ne hw h))
  · exact end733 c (B := w.B) (gv := []) (l.fm 8 rfl rfl) (by rw [List.append_nil]; exact List.Perm.swap _ _ _)
      ((l.hm.regs .rbx _ rfl).trans (h.fr.load (by simp))) (l.none rfl) l.pc

/-- **From `743`**: the file has ended. -/
theorem end743 (c : Cx Rt M S S0 k σ0 tb e R m0) {w : W} (hw : w.Ok)
    (h : Fm rt S σ0 R m0 8 σ w.L (ex ++ core m0 w) st.data) (hpc : st.pc = Host.addrOf (k + 743)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hsl := h.rt_slot c.he (l := "free") (by simp [runtimeSyms])
  refine Fm.step (ex' := [(528, w.B)]) (j := 750) c.hp w743 c.he c.hS' h [(reg m0 .rdi, 40)] [(gotAddr "free", 8)] hpc
    rfl rfl ⟨rfl, rfl, rfl, trivial⟩ (fun r hr ↦ by
      simp only [List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact c.he.out_win h.body.kept
      · exact hsl.1) (List.pairwise_singleton _ _) (fun r hr r' hr' ↦ by
      rw [List.mem_singleton] at hr hr'
      subst hr hr'
      exact slot_apart c.he.pre c.he.out.1 (Nat.succ_pos 39) (by simp [runtimeSyms])) trivial ⟨rfl, trivial⟩
    (fun x hx ↦ by rw [List.mem_singleton] at hx; subst hx; exact slot_kn hsl.2)
    ⟨alias0 (h.fr.load (x := reg m0 .rdi) (by simp)), trivial⟩ [(0, 0, 8), (1, 0, 8)] (by decide +kernel) rfl (by simp)
        rfl
    (fun r hr p hp ↦ by
      rw [List.mem_singleton] at hr
      subst hr
      exact Ent.out_in hp) ⟨fun st1 l ↦ ?_, fun st1 l ↦ ?_, trivial⟩
  · exact absurd l.hc.1 (Bool.eq_false_iff.mp (cap_ne hw h))
  · refine Eventually.bind ((l.fm 0 rfl rfl).free c l.pc ((l.hm.regs .rdi _ rfl).trans (h.fr.load (by simp)))
      (L' := [(w.B, 8192)]) (List.Perm.swap _ _ _) rfl) fun st2 ⟨σ', b, hk⟩ ↦ ?_
    exact end750 c b.fm (gv := []) (by rw [List.append_nil]) (hk [] (l.none rfl) fun _ h ↦ nomatch h) b.pc

/-- **From `95`**: the file is not open; the error at RBX is dropped. -/
theorem end95 (c : Cx Rt M S S0 k σ0 tb e R m0) (h : Fm rt S σ0 R m0 8 σ [] ex st.data)
    (h14 : reg st.data .r14 = reg m0 .rdi) (hbx : IoErrOk (reg st.data .rbx)) (hpc : st.pc = Host.addrOf (k + 95)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  refine Fm.step (ex' := []) (j := 0) c.hp w95 c.he c.hS' h [(reg m0 .rdi, 40)] [] hpc rfl rfl
    ⟨rfl, rfl, trivial⟩ (fun r hr ↦ by
      rw [List.append_nil, List.mem_singleton] at hr
      subst hr
      exact c.he.out_win h.body.kept) (List.pairwise_singleton _ _) (fun _ _ _ h ↦ nomatch h)
    ⟨h14.trans (BitVec.add_zero _).symm, trivial⟩ trivial (fun _ h ↦ nomatch h) trivial [(1, 0, 8)] (by decide +kernel)
    rfl (fun _ h ↦ nomatch h) rfl (fun r hr p hp ↦ by
      rw [List.mem_singleton] at hr
      subst hr
      exact Ent.out_in hp) ⟨fun st1 l ↦ ?_, fun st1 l ↦ ?_, fun st1 l ↦ ?_, trivial⟩
  iterate 2
    · obtain ⟨g1, g2, g3, g4⟩ := h.fr.back l.hm rfl (by decide +kernel) rfl saved_all l.pc
      exact .done _ (goal_of c l.body (l.none rfl) g1 g2 g3 g4)
  · exact absurd (boxed l.hc.2.1 l.hc.1) hbx

end

end

end ProverAsm.Runtime.Topo.Mount
