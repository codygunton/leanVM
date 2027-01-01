module

public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Runtime.X64.Topology.PathFwd.Entry
public import ProverAsm.Runtime.X64.Topology.PathFwd.StripPrefixWalks
public import ProverAsm.Heavy
import all ProverAsm.Runtime.X64.Topology.PathFwd.StripPrefixWalks

/-!
# `Path::_strip_prefix` meets its contract

The rounds are `_starts_with`'s. Before it takes a component off `p`, the code saves `p`'s iterator (`Sv`): its path at
`456` and in R12, `front`, `back` and the root flag in R13, RBX and R14. When nothing is left of `q`, it gives the saved
path to `as_path`, whose result is a part of it.
-/

namespace ProverAsm.Runtime.Topo.StripPrefix

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverAsm.Runtime.Topo.PathBack hiding NextPre NextG
open ProverAsm.Runtime.Topo.PathFwd
open ProverX64V3Clmul.Runtime.PathStripPrefix (code jumpTargets)

@[expose] public section

/-- The registers that the function saves, by their place in the frame. -/
def rs : List (Nat × Reg64) := [(480, .rbx), (488, .r12), (496, .r13), (504, .r14), (512, .r15), (520, .rbp)]

/-- The registers that hold addresses in the frame. -/
def sv : List (Reg64 × Nat) := [(.rbp, 520), (.r15, 409)]

/-- What the function returns: nothing (RAX is `0`), or a part of `p`. -/
def Res (m0 m : MachineData) : Prop :=
  reg m .rax = 0 ∨ ∃ i j, i ≤ j ∧ j ≤ (reg m0 .rsi).toNat ∧ reg m .rax = reg m0 .rdi + BitVec.ofNat 64 i ∧
    (reg m .rdx).toNat = j - i

/-- What the function's run reaches. -/
def Goal [Host] (S : Nat) (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ MemEff S NoG m0 st.data ∧ Res m0 st.data) ∨ TopoStop st

/-- **The two iterators** in this frame. -/
abbrev Its (m0 m : MachineData) (s t h s' t' h' : Nat) : Prop :=
  Two 528 392 120 m0 m (reg m0 .rdi) (reg m0 .rsi).toNat (reg m0 .rdx) (reg m0 .rcx).toNat s t h s' t' h'

/-- **The saved iterator**: `s` bytes of `p` taken, the root flag's register at most `1`. -/
structure Sv (m0 m : MachineData) (s : Nat) : Prop where
  ptr : Fw 528 m0 m 456 8 (reg m0 .rdi + BitVec.ofNat 64 s).toNat
  len : (reg m .r12).toNat = (reg m0 .rsi).toNat - s
  root : (reg m .r14).toNat % 2 ^ 8 ≤ 1

/-- A leaf at a call: RSP at the frame's base, the arguments, the registers of the loop. -/
def callChk (L : SState) (x y : Nat) : Bool := rgChk L ((.rsp, 0) :: (.rdi, x) :: (.rsi, y) :: sv)

/-- The hypotheses: the callees' contracts and the stack. -/
structure Hyp [Host] (S S' A : Nat) : Prop where
  next : NextSpec S'
  eq : EqSpec S'
  asPath : AsPathMem A
  le : 32 ≤ S'
  stk : 528 + S' ≤ S
  stk' : 528 + A ≤ S

end

public section

section
variable [Host] {S S' A k : Nat} {m0 : MachineData} {st : MachineState} {s t h s' t' h' : Nat}

/-- A return, from a leaf that popped the caller's registers. -/
theorem ret (hI : In S 528 NoG rs [] m0 st.data) {E : Env} {L : SState} {st' : MachineState}
    (hE : EnvOf E st.data (regsOf 528 m0 [] [])) (hm : Match E L st'.data) (hI' : In S 528 NoG rs [] m0 st'.data)
    (hx : exitChk L 528 rs [] = true) (hpc : st'.pc = Int64.ofBitVec ((Sym.load 0 528 8).eval E))
    (hv : Res m0 st'.data) : Eventually (step1 Host.exe) (Goal S m0) st' := by
  obtain ⟨a, b, c⟩ := hI.done hE hm hI' hx hpc
  exact .done _ (.inl ⟨a, b, c, hv⟩)

/-- A return of nothing. -/
theorem ret0 (hI : In S 528 NoG rs [] m0 st.data) {E : Env} {L : SState} {st' : MachineState}
    (hE : EnvOf E st.data (regsOf 528 m0 [] [])) (hm : Match E L st'.data) (hI' : In S 528 NoG rs [] m0 st'.data)
    (hx : exitChk L 528 rs [] = true) (hpc : st'.pc = Int64.ofBitVec ((Sym.load 0 528 8).eval E))
    (ha : L.reg .rax = some (.lit 0)) : Eventually (step1 Host.exe) (Goal S m0) st' :=
  ret hI hE hm hI' hx hpc (.inl (hm.regs _ _ ha))

omit [Host] in
/-- The frame's base, as RSP at a call. -/
theorem base (h : Rg 528 m0 st.data [(.rsp, 0)]) : rspOf st.data = fr 528 m0 := h.1.trans (BitVec.add_zero _)

/-- **`as_path` on the saved iterator**, and the return. -/
theorem as_path (hH : Hyp S S' A) (hp : NativeRustcX64.Placed code k) (F : Fn S 528 480 NoG rs m0) (h : TwoPre S m0)
    (hI : In S 528 NoG rs [] m0 st.data) (hr : Rg 528 m0 st.data ((.rsp, 0) :: (.rdi, 280) :: sv))
    (hs : s ≤ (reg m0 .rsi).toNat) (hp1 : Fw 528 m0 st.data 280 8 (reg m0 .rdi + BitVec.ofNat 64 s).toNat)
    (hp2 : Fw 528 m0 st.data 288 8 ((reg m0 .rsi).toNat - s)) {fr1 : Nat} (hp3 : Fw 528 m0 st.data 336 1 fr1) {rt : Nat}
    (hp4 : Fw 528 m0 st.data 338 1 rt) (hrt : rt ≤ 1) (hpc : st.pc = Kraken.label! asPathLabel)
    (hret : retOf st.data = Host.addrOf (k + 143)) : Eventually (step1 Host.exe) (Goal S m0) st := by
  have hsp := base ⟨hr.1, trivial⟩
  have e9 : ∀ {x : Nat}, reg st.data .rdi + BitVec.ofNat 64 x = fr 528 m0 + BitVec.ofNat 64 (280 + x) := fun {x} ↦ by
    rw [hr.2.1, addr_add]
  have pre : AsPathPre A (reg m0 .rdi + BitVec.ofNat 64 s) ((reg m0 .rsi).toNat - s) fr1 rt st.data :=
    { stk := hI.stack F hsp hH.stk'
      df := hI.df
      self := by rw [hr.2.1]; exact hI.frameOff F hsp hH.stk' (by decide) (by decide) (by decide)
      path := hI.off F hsp hH.stk' (off_part h.p (by omega))
      comps := ⟨by rw [hr.2.1]; exact hp1, by rw [e9]; exact hp2, by rw [e9]; exact hp3, by rw [e9]; exact hp4⟩
      root := hrt }
  refine Eventually.bind ((hH.asPath _ _ _ _).apply hpc pre) fun st2 ⟨hpc2, hsp2, e, i, j, h1, h2, h3, h4, _⟩ ↦ ?_
  have hG : Within 528 m0 [] NoG := fun _ h ↦ h.elim
  have hI2 := call_in F hI hsp hH.stk' e hG (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h)
  have hr2 : Rg 528 m0 st2.data ((.rsp, 8) :: sv) :=
    .back e.saved.1 (hsp2.trans (by rw [hsp])) (by decide) hr.2.2
  refine fwalk hp F hI2 (l := [(.rsp, 8), (.rbp, 520)]) ⟨hr2.1, hr2.2.1, trivial⟩ w143 0 (by decide +kernel)
    (hpc2.trans hret) trivial ⟨fun E st3 hE hm _ hpc3 hI3 ↦ ?_, trivial⟩
  refine ret hI2 hE hm hI3 (by decide +kernel) hpc3 (.inr ⟨s + i, s + j, by omega, by omega, ?_, ?_⟩)
  · exact (hE.keepR hm (q := .rax) rfl).trans (h3.trans (addr_add _ _ _))
  · exact (congrArg BitVec.toNat (hE.keepR hm (q := .rdx) rfl)).trans (h4.trans (by omega))

/-- **Nothing left of `q`**: `as_path` on the saved iterator, if its root flag is not that of no iterator, `2`. -/
theorem give (hH : Hyp S S' A) (hp : NativeRustcX64.Placed code k) (F : Fn S 528 480 NoG rs m0) (h : TwoPre S m0)
    (hI : In S 528 NoG rs [] m0 st.data) (hpc : st.pc = Host.addrOf (k + 109))
      (hr : Rg 528 m0 st.data ((.rsp, 8) :: sv))
    (hs : s ≤ (reg m0 .rsi).toNat) (hS : Sv m0 st.data s) : Eventually (step1 Host.exe) (Goal S m0) st :=
  fwalk hp F hI hr w109 143 (by decide +kernel) hpc trivial
    ⟨fun _ _ hE hm _ hpc' hI' ↦ as_path hH hp F h hI' (.leaf hE hm (by decide +kernel)) hs
        (fw_copy hE hm (src := 456) (by decide) (by decide +kernel) hS.ptr)
        (hS.len ▸ fw_reg hE hm (r := .r12) (by decide) (by decide +kernel))
        (fw_low hE hm (r := .r13) (by decide) (by decide +kernel))
        (fw_low hE hm (r := .r14) (by decide) (by decide +kernel)) hS.root hpc'.1 hpc'.2,
      fun _ _ hE hm _ hpc' hI' ↦ ret0 hI hE hm hI' (by decide +kernel) hpc' rfl, trivial⟩

/-- **After `eq`**: a return of nothing, or the next round. -/
theorem after_eq (hp : NativeRustcX64.Placed code k) (F : Fn S 528 480 NoG rs m0) (hI : In S 528 NoG rs [] m0 st.data)
    (hpc : st.pc = Host.addrOf (k + 86)) (hr : Rg 528 m0 st.data ((.rsp, 8) :: sv)) (h2 : Its m0 st.data s 2 h s' t' h')
    (cont : ∀ st', In S 528 NoG rs [] m0 st'.data → Its m0 st'.data s 2 h s' t' h' → Sv m0 st'.data s →
      Rg 528 m0 st'.data ((.rsp, 0) :: (.rdi, 64) :: (.rsi, 392) :: sv) → st'.pc = Kraken.label! nextLabel →
      retOf st'.data = Host.addrOf (k + 65) → Eventually (step1 Host.exe) (Goal S m0) st') :
    Eventually (step1 Host.exe) (Goal S m0) st := by
  have kn : ∀ g, g < 2 ^ 8 → h = g → AllOf (fun w ↦ w.r = 0 ∧ w.n = 1 ∧ ∃ v < 2 ^ 8, w.v = .lit v ∧
      Fw 528 m0 st.data w.off 1 v) (kn g) := fun g hg e ↦
    ⟨⟨rfl, rfl, 255, by decide, rfl, h2.tag⟩, ⟨rfl, rfl, 2, by decide, rfl, h2.cp.front⟩,
      ⟨rfl, rfl, 2, by decide, rfl, h2.cp.back⟩, ⟨rfl, rfl, g, hg, rfl, e ▸ h2.cp.root⟩, trivial⟩
  have again : ∀ {E : Env} {L : SState} {st' : MachineState}, EnvOf E st.data (regsOf 528 m0 [] []) → Match E L
      st'.data →
      In S 528 NoG rs [] m0 st'.data →
      st'.pc = Kraken.label! nextLabel ∧ retOf st'.data = Host.addrOf (k + 65) →
      againChk L 392 h = true → keepsChk L (cpWs 120) = true → callChk L 64 392 = true →
      copyChk L 456 392 8 = true → L.reg .r12 = some (.load 0 400 8) → L.reg .r14 = some (.lit h) →
      Eventually (step1 Host.exe) (Goal S m0) st' := fun {_ _ st'} hE hm hI' hpc' ha hk hr' hc c1 c2 ↦
    cont _ hI' (h2.again hE hm (by decide) ha hk)
      ⟨fw_copy hE hm (by decide) hc h2.cp.ptr,
        (congrArg BitVec.toNat (hm.regs _ _ c1)).trans (hE.loadN (r := 0) rfl h2.cp.len (word_lt h2.cp.len)), by
          have h3 := h2.pp.root
          have h4 : (reg st'.data .r14).toNat % 2 ^ 8 = h :=
            (congrArg (·.toNat % 2 ^ 8) (hm.regs _ _ c2)).trans (lit_lo (by omega))
          omega⟩ (.leaf hE hm hr') hpc'.1 hpc'.2
  have hh : h = 0 ∨ h = 1 := by have := h2.pp.root; omega
  rcases hh with h0 | h0
  · refine fwalk hp F hI hr w86a 65 (by decide +kernel) hpc (kn 0 (by decide) h0)
      ⟨fun _ _ hE hm _ hpc' hI' ↦ ret0 hI hE hm hI' (by decide +kernel) hpc' rfl,
        fun _ _ hE hm _ hpc' hI' ↦ again hE hm hI' hpc' (by subst h0; decide +kernel) (by decide +kernel)
          (by decide +kernel) (by decide +kernel) rfl (by subst h0; rfl), trivial⟩
  · refine fwalk hp F hI hr w86b 65 (by decide +kernel) hpc (kn 1 (by decide) h0)
      ⟨fun _ _ hE hm _ hpc' hI' ↦ ret0 hI hE hm hI' (by decide +kernel) hpc' rfl,
        fun _ _ hE hm _ hpc' hI' ↦ again hE hm hI' hpc' (by subst h0; decide +kernel) (by decide +kernel)
          (by decide +kernel) (by decide +kernel) rfl (by subst h0; rfl), trivial⟩

/-- **The rounds**, from the call of `next` on `p`, by the bytes left of `p`. -/
theorem rounds (hH : Hyp S S' A) (hp : NativeRustcX64.Placed code k) (F : Fn S 528 480 NoG rs m0) (h : TwoPre S m0) (c : Nat) :
    ∀ s t h1 s' t' h2 st, (reg m0 .rsi).toNat - s ≤ c → In S 528 NoG rs [] m0 st.data →
      Its m0 st.data s t h1 s' t' h2 → Sv m0 st.data s →
      Rg 528 m0 st.data ((.rsp, 0) :: (.rdi, 64) :: (.rsi, 392) :: sv) → st.pc = Kraken.label! nextLabel →
      retOf st.data = Host.addrOf (k + 65) → Eventually (step1 Host.exe) (Goal S m0) st := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
  intro s t h1 s' t' h2 st hc hI hT hS hr hpc hret
  have nk : ∀ r ∈ ([] : List Reg64), calleeSaved r = true := fun _ h ↦ nomatch h
  have b0 : rspOf st.data = fr 528 m0 := base ⟨hr.1, trivial⟩
  -- the first path
  refine next_call hH.next F hI nk hH.le hH.stk b0 hr.2.1 hr.2.2.1 (by decide) (by decide) (by decide) h.p hT.cp hT.pp
      hpc
    (fun _ ↦ .inr) fun st1 hpc1 hsp1 hI1 hs1 keep1 res1 ↦ ?_
  have hr1 : Rg 528 m0 st1.data ((.rsp, 8) :: sv) := .back hs1 hsp1 (by decide) hr.2.2.2
  have cq1 : Cp 528 m0 st1.data 120 (reg m0 .rdx + BitVec.ofNat 64 s') ((reg m0 .rcx).toNat - s') t' h2 :=
    ⟨keep1 _ _ _ (by decide) (by decide) hT.cq.ptr, keep1 _ _ _ (by decide) (by decide) hT.cq.len,
      keep1 _ _ _ (by decide) (by decide) hT.cq.front, keep1 _ _ _ (by decide) (by decide) hT.cq.back,
      keep1 _ _ _ (by decide) (by decide) hT.cq.root⟩
  have tag1 := keep1 _ _ _ (by decide) (by decide) hT.tag
  have ptr1 := keep1 _ _ _ (by decide) (by decide) hS.ptr
  -- the second
  refine fwalk hp F hI1 hr1 w65 68 (by decide +kernel) (hpc1.trans hret) trivial
    ⟨fun E st2 hE hm _ hpc2 hI2 ↦ ?_, trivial⟩
  have hr2 : Rg 528 m0 st2.data ((.rsp, 0) :: (.rdi, 8) :: (.rsi, 120) :: sv) := .leaf hE hm (by decide +kernel)
  refine next_call hH.next F hI2 nk hH.le hH.stk (base ⟨hr2.1, trivial⟩) hr2.2.1 hr2.2.2.1 (by decide) (by decide)
    (by decide) h.q (cq1.leaf hE hm (by decide) (by decide +kernel)) hT.pq hpc2.1 (fun _ ↦ .inr)
    fun st3 hpc3 hsp3 hI3 hs3 keep3 res3 ↦ ?_
  have hr3 : Rg 528 m0 st3.data ((.rsp, 8) :: sv) := .back hs3 hsp3 (by decide) hr2.2.2.2
  have fwd : ∀ {o n v : Nat}, o + n ≤ 528 → firstOverlap 0 o n w65.S0.mem = none →
      (∀ w ∈ [(8, 24), (120, 16), (120 + 56, 1)], o + n ≤ w.1 ∨ w.1 + w.2 ≤ o) → Fw 528 m0 st1.data o n v →
      Fw 528 m0 st3.data o n v := fun ho hc hd hw ↦ keep3 _ _ _ ho hd (fw_leaf hE hm (by omega) hc hw)
  have tag3 := fwd (by decide) (by decide +kernel) (by decide) tag1
  -- the saved iterator
  have kr : ∀ r, calleeSaved r = true → w65.S0.reg r = some (.reg r) → reg st3.data r = reg st.data r := fun r h3 h4 ↦
    (hs3 r h3).trans ((hE.keepR hm h4).trans (hs1 r h3))
  have S3 : Sv m0 st3.data s := ⟨fwd (by decide) (by decide +kernel) (by decide) ptr1,
    by rw [kr .r12 rfl rfl]; exact hS.len, by rw [kr .r14 rfl rfl]; exact hS.root⟩
  obtain ⟨v2, hv2⟩ : ∃ v, Fw 528 m0 st3.data 8 1 v := by
    rcases res3 with ⟨h3, -⟩ | ⟨_, _, _, _, _, _, _, hi, _⟩
    · exact ⟨255, h3⟩
    · exact ⟨_, hi.tag⟩
  obtain ⟨v1, hv1, hn1⟩ : ∃ v, Fw 528 m0 st3.data 64 1 v ∧ (v ≠ 255 → Fw 528 m0 st1.data 64 1 v) := by
    rcases res1 with ⟨h3, -⟩ | ⟨_, _, _, _, _, _, _, hi, _⟩
    · exact ⟨255, fwd (by decide) (by decide +kernel) (by decide) h3, fun _ ↦ h3⟩
    · exact ⟨_, fwd (by decide) (by decide +kernel) (by decide) hi.tag, fun _ ↦ hi.tag⟩
  have e1 : ∀ {E : Env}, EnvOf E st3.data (regsOf 528 m0 [] []) →
      (SBool.cmp .eq .W8 (.load 0 64 1) (.lit 18446744073709551615)).eval E = decide (v1 = 255) := fun hE ↦
    tag_val (by rw [(fw_load hE hv1).2]; exact Nat.mod_eq_of_lt (fw_load hE hv1).1)
  have e2 : ∀ {E : Env}, EnvOf E st3.data (regsOf 528 m0 [] []) →
      (SBool.cmp .eq .W8 (.un (.zext .W8) .W32 (.load 0 8 1)) (.lit 18446744073709551615)).eval E = decide (v2 = 255) :=
    fun hE ↦ tag_val (by rw [zext_val (fw_load hE hv2).2 (fw_load hE hv2).1]; exact Nat.mod_eq_of_lt (fw_load hE hv2).1)
  have out : ∀ {E : Env} {L : SState} {st' : MachineState}, EnvOf E st3.data (regsOf 528 m0 [] []) →
      Match E L st'.data → In S 528 NoG rs [] m0 st'.data → st'.pc = Host.addrOf (k + 109) →
      rgChk L ((.rsp, 8) :: sv) = true → firstOverlap 0 456 8 L.mem = none → L.reg .r12 = some (.reg .r12) →
      L.reg .r14 = some (.reg .r14) → Eventually (step1 Host.exe) (Goal S m0) st' :=
    fun hE hm hI' hpc' c1 c2 c3 c4 ↦
      give hH hp F h hI' hpc' (.leaf hE hm c1) hT.pp.le ⟨fw_leaf hE hm (by decide) c2 S3.ptr,
        (congrArg BitVec.toNat (hE.keepR hm c3)).trans S3.len,
        Nat.le_trans (Nat.le_of_eq (congrArg (·.toNat % 2 ^ 8) (hE.keepR hm c4))) S3.root⟩
  refine fwalk hp F hI3 hr3 w68 86 (by decide +kernel) (hpc3.trans hpc2.2) trivial
    ⟨fun _ _ hE hm _ hpc4 hI4 ↦ ret0 hI3 hE hm hI4 (by decide +kernel) hpc4 rfl,
      fun _ _ hE hm _ hpc4 hI4 ↦ out hE hm hI4 hpc4 (by decide +kernel) (by decide +kernel) rfl rfl,
      fun _ _ hE hm _ hpc4 hI4 ↦ out hE hm hI4 hpc4 (by decide +kernel) (by decide +kernel) rfl rfl,
      fun E st4 hE hm hc4 hpc4 hI4 ↦ ?_, trivial⟩
  -- a component of each
  have h3 := of_decide_eq_false ((e2 hE).symm.trans hc4.1)
  have h4 := of_decide_eq_false ((e1 hE).symm.trans hc4.2.1)
  rcases res1 with ⟨h5, -⟩ | ⟨s1, u1, j1, l1, hlt, cp1, pp1, i1, -⟩
  · exact absurd (word_uniq (hn1 h4) h5) h4
  rcases res3 with ⟨h5, -⟩ | ⟨s2, u2, j2, l2, -, cq3, pq3, i2, -⟩
  · exact absurd (word_uniq hv2 h5) h3
  have i1' : Item 528 m0 st3.data 64 (reg m0 .rdi) (reg m0 .rsi).toNat u1 j1 l1 :=
    ⟨i1.ge, i1.le, fwd (by decide) (by decide +kernel) (by decide) i1.tag,
      fun h9 ↦ fwd (by decide) (by decide +kernel) (by decide) (i1.ptr h9),
      fun h9 ↦ fwd (by decide) (by decide +kernel) (by decide) (i1.len h9), i1.part⟩
  have T3 : Its m0 st3.data s1 2 h1 s2 2 h2 :=
    ⟨⟨fwd (by decide) (by decide +kernel) (by decide) cp1.ptr, fwd (by decide) (by decide +kernel) (by decide) cp1.len,
      fwd (by decide) (by decide +kernel) (by decide) cp1.front, fwd (by decide) (by decide +kernel) (by decide)
        cp1.back,
      fwd (by decide) (by decide +kernel) (by decide) cp1.root⟩, cq3, pp1, pq3, tag3⟩
  have T4 := T3.leaf hE hm (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hr4 : Rg 528 m0 st4.data ((.rsp, 0) :: (.rdi, 280) :: (.rsi, 336) :: sv) := .leaf hE hm (by decide +kernel)
  refine eq_call hH.eq F hI4 nk hH.stk h.df (by decide) (base ⟨hr4.1, trivial⟩) hr4.2.1 hr4.2.2.1 (by decide) (by decide) h.p h.q h.slot
    h.got (i1'.copy hE hm (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (i2.copy hE hm (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)) hpc4.1
    fun st5 hpc5 hsp5 hI5 hs5 keep5 _ ↦ ?_
  have T5 : Its m0 st5.data s1 2 h1 s2 2 h2 :=
    ⟨⟨keep5 _ _ _ (by decide) T4.cp.ptr, keep5 _ _ _ (by decide) T4.cp.len, keep5 _ _ _ (by decide) T4.cp.front,
      keep5 _ _ _ (by decide) T4.cp.back, keep5 _ _ _ (by decide) T4.cp.root⟩,
      ⟨keep5 _ _ _ (by decide) T4.cq.ptr, keep5 _ _ _ (by decide) T4.cq.len, keep5 _ _ _ (by decide) T4.cq.front,
        keep5 _ _ _ (by decide) T4.cq.back, keep5 _ _ _ (by decide) T4.cq.root⟩, T4.pp, T4.pq,
      keep5 _ _ _ (by decide) T4.tag⟩
  exact after_eq hp F hI5 (hpc5.trans hpc4.2) (.back hs5 hsp5 (by decide) hr4.2.2.2) T5
    fun st6 hI6 T6 S6 hr6 hpc6 hret6 ↦
      ih ((reg m0 .rsi).toNat - s1) (by have := pp1.le; omega) s1 2 h1 s2 2 h2 st6 (Nat.le_refl _) hI6 T6 S6 hr6 hpc6
        hret6

/-- **From the entry to the first call.** -/
theorem strip_mem (hH : Hyp S S' A) (hp : NativeRustcX64.Placed code k) (hk : Kraken.label! stripPrefixLabel = Host.addrOf k)
    (h : TwoPre S m0) : Eventually (step1 Host.exe) (Goal S m0) ⟨m0, Kraken.label! stripPrefixLabel⟩ := by
  have F0 : Fn S 528 528 NoG [] m0 :=
    ⟨h.stk, Nat.le_trans (Nat.le_add_right _ _) hH.stk, Nat.le_refl _, fun _ h ↦ (nomatch h), fun _ h ↦ h.elim⟩
  have F : Fn S 528 480 NoG rs m0 := F0.re (by decide) (by decide)
  have rest : ∀ st', st'.pc = Host.addrOf (k + 25) → In S 528 NoG rs [] m0 st'.data → At25 528 .r8 m0 st'.data →
      Eventually (step1 Host.exe) (Goal S m0) st' := fun st' hpc hI h25 ↦ by
    refine fwalk hp F hI h25.rg w25 65 (by decide +kernel) hpc trivial
      ⟨fun E st2 hE hm _ hpc2 hI2 ↦ ?_, fun _ _ _ _ hc _ _ ↦ ?_, trivial⟩
    · obtain ⟨h1, h2, hT, e1⟩ := Two.begin h25 hE hm (c := 392) (c' := 120) (by decide) (by decide +kernel)
      refine rounds hH hp F h _ 0 1 h1 0 1 h2 st2 (Nat.le_refl _) hI2 hT ⟨?_, ?_, ?_⟩ (.leaf hE hm (by decide +kernel))
        hpc2.1 hpc2.2
      · have h3 := fw_reg hE hm (o := 456) (r := .rdi) (by decide) (by decide +kernel)
        rw [h25.rdi] at h3
        rw [show reg m0 .rdi + BitVec.ofNat 64 0 = reg m0 .rdi from BitVec.add_zero _]
        exact h3
      · exact congrArg BitVec.toNat ((hm.regs .r12 _ rfl).trans ((hE.regv .rsi).trans h25.rsi))
      · have h3 := hT.pp.root
        have h4 : (reg st2.data .r14).toNat % 2 ^ 8 = h1 := (congrArg (·.toNat % 2 ^ 8) (hm.regs .r14 _ rfl)).trans
          (lo_trunc32.trans ((congrArg (·.toNat % 2 ^ 8) (hE.regv .r8)).trans e1))
        omega
    · exact absurd ((tag_val (lo_merge.trans (lit_lo (c := 255) (by decide)))).symm.trans hc.1) (by decide)
  have e0 : ∀ {x : BitVec 64}, x.toNat = 0 → x = 0#64 := fun hx ↦ eq_ofNat hx
  rcases Nat.eq_zero_or_pos (reg m0 .rsi).toNat with hn | hn <;>
    rcases Nat.eq_zero_or_pos (reg m0 .rcx).toNat with hn' | hn'
  · exact entry_walk hp F0 h hk (by decide) false false (e0 hn) (e0 hn') wE00 (by decide +kernel) (by decide +kernel)
      rest
  · exact entry_walk hp F0 h hk (by decide) false true (e0 hn) hn' wE01 (by decide +kernel) (by decide +kernel) rest
  · exact entry_walk hp F0 h hk (by decide) true false hn (e0 hn') wE10 (by decide +kernel) (by decide +kernel) rest
  · exact entry_walk hp F0 h hk (by decide) true true hn hn' wE11 (by decide +kernel) (by decide +kernel) rest

/-- **`Path::_strip_prefix` meets its contract**, from those of `next`, `eq` and `as_path`. -/
theorem strip_prefix_spec (hH : Hyp S S' A) (hp : NativeRustcX64.Placed code k) (hk : Kraken.label! stripPrefixLabel = Host.addrOf k)
    (rt : Runtime) : StripPrefixSpec rt S := fun _ _ h ↦
  Eventually.mono (strip_mem hH hp hk (.of h)) fun _ hs ↦
    hs.imp_left fun ⟨a, b, e, h1⟩ ↦ ⟨a, b, eff_noG h e, h1⟩

end

end

#guard_axioms strip_prefix_spec

end ProverAsm.Runtime.Topo.StripPrefix
