module

public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Runtime.X64.Topology.PathFwd.Entry
public import ProverAsm.Runtime.X64.Topology.PathFwd.StartsWithWalks
public import ProverAsm.Heavy
import all ProverAsm.Runtime.X64.Topology.PathFwd.StartsWithWalks

/-!
# `Path::_starts_with` meets its contract

A round takes one component off each path (`next` twice) and compares them (`eq`). It keeps (`Inv`): if `q` has a byte
other than `/` and `.`, then `p` has one, or what is left of `q` has. AL is `1` only when nothing is left of `q`.
The rounds end because `next` takes at least a byte off `p`.
-/

namespace ProverAsm.Runtime.Topo.StartsWith

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverAsm.Runtime.Topo.PathBack hiding NextPre NextG
open ProverAsm.Runtime.Topo.PathFwd
open ProverX64V3Clmul.Runtime.PathStartsWith (code jumpTargets)

@[expose] public section

/-- The registers that the function saves, by their place in the frame. -/
def rs : List (Nat × Reg64) := [(400, .rbx), (408, .r12), (416, .r13), (424, .r14), (432, .r15), (440, .rbp)]

/-- The registers that hold addresses in the frame. -/
def sv : List (Reg64 × Nat) := [(.rbp, 440), (.rbx, 176), (.r12, 8), (.r13, 232), (.r15, 353)]

/-- What the function's run reaches. -/
def Goal [Host] (S : Nat) (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ MemEff S NoG m0 st.data ∧
    (reg st.data .rax).toNat % 2 ^ 8 ≤ 1 ∧ ((reg st.data .rax).toNat % 2 ^ 8 = 1 →
      PathOrd m0.dmem (reg m0 .rdx) (reg m0 .rcx).toNat → PathOrd m0.dmem (reg m0 .rdi) (reg m0 .rsi).toNat)) ∨ TopoStop
        st

/-- **The two iterators** in this frame. -/
abbrev Its (m0 m : MachineData) (s t h s' t' h' : Nat) : Prop :=
  Two 448 336 232 m0 m (reg m0 .rdi) (reg m0 .rsi).toNat (reg m0 .rdx) (reg m0 .rcx).toNat s t h s' t' h'

/-- **What a round keeps**, with `s'` bytes of `q` taken. -/
def Inv (m0 : MachineData) (s' : Nat) : Prop :=
  PathOrd m0.dmem (reg m0 .rdx) (reg m0 .rcx).toNat → PathOrd m0.dmem (reg m0 .rdi) (reg m0 .rsi).toNat ∨
    PathOrd m0.dmem (reg m0 .rdx + BitVec.ofNat 64 s') ((reg m0 .rcx).toNat - s')

/-- A leaf at a call: RSP at the frame's base, the arguments, the registers of the loop. -/
def callChk (L : SState) (x y : Nat) : Bool := rgChk L ((.rsp, 0) :: (.rdi, x) :: (.rsi, y) :: sv)

/-- The hypotheses: the callees' contracts and the stack. -/
structure Hyp [Host] (S S' : Nat) : Prop where
  next : NextSpec S'
  eq : EqSpec S'
  le : 32 ≤ S'
  stk : 448 + S' ≤ S

end

public section

section
variable [Host] {S S' k : Nat} {m0 : MachineData} {st : MachineState} {s t h s' t' h' : Nat}

/-- A return, from a leaf that popped the caller's registers. -/
theorem ret (hI : In S 448 NoG rs [] m0 st.data) {E : Env} {L : SState} {st' : MachineState}
    (hE : EnvOf E st.data (regsOf 448 m0 [] [])) (hm : Match E L st'.data) (hI' : In S 448 NoG rs [] m0 st'.data)
    (hx : exitChk L 448 rs [] = true) (hpc : st'.pc = Int64.ofBitVec ((Sym.load 0 448 8).eval E)) {v : Nat}
    (hv : (reg st'.data .rax).toNat % 2 ^ 8 = v) (h1 : v ≤ 1)
    (h2 : v = 1 → PathOrd m0.dmem (reg m0 .rdx) (reg m0 .rcx).toNat →
      PathOrd m0.dmem (reg m0 .rdi) (reg m0 .rsi).toNat) : Eventually (step1 Host.exe) (Goal S m0) st' := by
  subst hv
  obtain ⟨a, b, c⟩ := hI.done hE hm hI' hx hpc
  exact .done _ (.inl ⟨a, b, c, h1, h2⟩)

omit [Host] in
/-- The frame's base, as RSP at a call. -/
theorem base (h : Rg 448 m0 st.data [(.rsp, 0)]) : rspOf st.data = fr 448 m0 := h.1.trans (BitVec.add_zero _)

/-- **After `eq`**: a return with AL at `0`, or the next round. -/
theorem after_eq (hp : NativeRustcX64.Placed code k) (F : Fn S 448 400 NoG rs m0) (hI : In S 448 NoG rs [] m0 st.data)
    (hpc : st.pc = Host.addrOf (k + 81)) (hr : Rg 448 m0 st.data ((.rsp, 8) :: sv)) (h2 : Its m0 st.data s 2 h s' t' h')
    (cont : ∀ st', (reg st.data .rax).toNat % 2 ^ 8 ≠ 0 → In S 448 NoG rs [] m0 st'.data → Its m0 st'.data s 2 h s' t'
        h' →
      Rg 448 m0 st'.data ((.rsp, 0) :: (.rdi, 64) :: (.rsi, 336) :: sv) → st'.pc = Kraken.label! nextLabel →
      retOf st'.data = Host.addrOf (k + 61) → Eventually (step1 Host.exe) (Goal S m0) st') :
    Eventually (step1 Host.exe) (Goal S m0) st := by
  have kn : ∀ g, g < 2 ^ 8 → h = g → AllOf (fun w ↦ w.r = 0 ∧ w.n = 1 ∧ ∃ v < 2 ^ 8, w.v = .lit v ∧
      Fw 448 m0 st.data w.off 1 v) (kn g) := fun g hg e ↦
    ⟨⟨rfl, rfl, 255, by decide, rfl, h2.tag⟩, ⟨rfl, rfl, 2, by decide, rfl, h2.cp.front⟩,
      ⟨rfl, rfl, 2, by decide, rfl, h2.cp.back⟩, ⟨rfl, rfl, g, hg, rfl, e ▸ h2.cp.root⟩, trivial⟩
  have cond : ∀ {E : Env}, EnvOf E st.data (regsOf 448 m0 [] []) →
      (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.reg .rax)) (.lit 0)).eval E =
        decide ((reg st.data .rax).toNat % 2 ^ 8 = 0) := fun hE ↦
    byte_eq (lo_and.trans (congrArg (·.toNat % 2 ^ 8) (hE.regv .rax))) (by decide)
  have stop : ∀ {E : Env} {L : SState} {st' : MachineState}, EnvOf E st.data (regsOf 448 m0 [] []) → Match E L
      st'.data →
      In S 448 NoG rs [] m0 st'.data → st'.pc = Int64.ofBitVec ((Sym.load 0 448 8).eval E) →
      exitChk L 448 rs [] = true → L.reg .rax = some (.bin .merge .W8 (.reg .rax)
        (.ite (.not (.cmp .eq .W8 (.bin .merge .W8 (.reg .r14) (.lit 2)) (.lit 2))) (.lit 1) (.lit 0))) →
      Eventually (step1 Host.exe) (Goal S m0) st' := fun {E _ _} hE hm hI' hpc' hx ha ↦ by
    refine ret hI hE hm hI' hx hpc' (v := 0) ?_ (Nat.zero_le _) fun h0 ↦ absurd h0 (by decide)
    refine (congrArg (·.toNat % 2 ^ 8) (hm.regs _ _ ha)).trans (set_val.trans ?_)
    have h1 : (SBool.cmp .eq .W8 (.bin .merge .W8 (.reg .r14) (.lit 2)) (.lit 2)).eval E = true :=
      byte_eq (lo_merge.trans (lit_lo (by decide))) (by decide)
    show (if (!(SBool.cmp .eq .W8 (.bin .merge .W8 (.reg .r14) (.lit 2)) (.lit 2)).eval E) then 1 else 0) = 0
    rw [h1]
    rfl
  have again : ∀ {E : Env} {L : SState} {st' : MachineState}, EnvOf E st.data (regsOf 448 m0 [] []) → Match E L
      st'.data →
      In S 448 NoG rs [] m0 st'.data →
      st'.pc = Kraken.label! nextLabel ∧ retOf st'.data = Host.addrOf (k + 61) →
      (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.reg .rax)) (.lit 0)).eval E = false →
      againChk L 336 h = true → keepsChk L (cpWs 232) = true → callChk L 64 336 = true →
      Eventually (step1 Host.exe) (Goal S m0) st' := fun {E _ _} hE hm hI' hpc' hc ha hk hr' ↦
    cont _ (of_decide_eq_false ((cond hE).symm.trans hc)) hI' (h2.again hE hm (by decide) ha hk) (.leaf hE hm hr')
      hpc'.1 hpc'.2
  have hh : h = 0 ∨ h = 1 := by have := h2.pp.root; omega
  rcases hh with h0 | h0
  · refine fwalk hp F hI hr w81a 61 (by decide +kernel) hpc (kn 0 (by decide) h0)
      ⟨fun _ _ hE hm _ hpc' hI' ↦ stop hE hm hI' hpc' (by decide +kernel) rfl,
        fun _ _ hE hm hc hpc' hI' ↦ again hE hm hI' hpc' hc.1 (by subst h0; decide +kernel) (by decide +kernel)
          (by decide +kernel), trivial⟩
  · refine fwalk hp F hI hr w81b 61 (by decide +kernel) hpc (kn 1 (by decide) h0)
      ⟨fun _ _ hE hm _ hpc' hI' ↦ stop hE hm hI' hpc' (by decide +kernel) rfl,
        fun _ _ hE hm hc hpc' hI' ↦ again hE hm hI' hpc' hc.1 (by subst h0; decide +kernel) (by decide +kernel)
          (by decide +kernel), trivial⟩

/-- **The rounds**, from the call of `next` on `p`, by the bytes left of `p`. -/
theorem rounds (hH : Hyp S S') (hp : NativeRustcX64.Placed code k) (F : Fn S 448 400 NoG rs m0) (h : TwoPre S m0) (c : Nat) :
    ∀ s t h1 s' t' h2 st, (reg m0 .rsi).toNat - s ≤ c → In S 448 NoG rs [] m0 st.data →
      Its m0 st.data s t h1 s' t' h2 → Rg 448 m0 st.data ((.rsp, 0) :: (.rdi, 64) :: (.rsi, 336) :: sv) → Inv m0 s' →
      st.pc = Kraken.label! nextLabel → retOf st.data = Host.addrOf (k + 61) →
      Eventually (step1 Host.exe) (Goal S m0) st := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
  intro s t h1 s' t' h2 st hc hI hT hr hinv hpc hret
  have nk : ∀ r ∈ ([] : List Reg64), calleeSaved r = true := fun _ h ↦ nomatch h
  have b0 : rspOf st.data = fr 448 m0 := base ⟨hr.1, trivial⟩
  -- the first path
  refine next_call hH.next F hI nk hH.le hH.stk b0 hr.2.1 hr.2.2.1 (by decide) (by decide) (by decide) h.p hT.cp hT.pp
      hpc
    (fun _ ↦ .inr) fun st1 hpc1 hsp1 hI1 hs1 keep1 res1 ↦ ?_
  have hr1 : Rg 448 m0 st1.data ((.rsp, 8) :: sv) := .back hs1 hsp1 (by decide) hr.2.2.2
  have cq1 : Cp 448 m0 st1.data 232 (reg m0 .rdx + BitVec.ofNat 64 s') ((reg m0 .rcx).toNat - s') t' h2 :=
    ⟨keep1 _ _ _ (by decide) (by decide) hT.cq.ptr, keep1 _ _ _ (by decide) (by decide) hT.cq.len,
      keep1 _ _ _ (by decide) (by decide) hT.cq.front, keep1 _ _ _ (by decide) (by decide) hT.cq.back,
      keep1 _ _ _ (by decide) (by decide) hT.cq.root⟩
  have tag1 := keep1 _ _ _ (by decide) (by decide) hT.tag
  -- the second
  refine fwalk hp F hI1 hr1 w61 64 (by decide +kernel) (hpc1.trans hret) trivial
    ⟨fun E st2 hE hm _ hpc2 hI2 ↦ ?_, trivial⟩
  have hr2 : Rg 448 m0 st2.data ((.rsp, 0) :: (.rdi, 8) :: (.rsi, 232) :: sv) := .leaf hE hm (by decide +kernel)
  refine next_call hH.next F hI2 nk hH.le hH.stk (base ⟨hr2.1, trivial⟩) hr2.2.1 hr2.2.2.1 (by decide) (by decide)
    (by decide) h.q (cq1.leaf hE hm (by decide) (by decide +kernel)) hT.pq hpc2.1 (fun _ ↦ .inr)
    fun st3 hpc3 hsp3 hI3 hs3 keep3 res3 ↦ ?_
  have hr3 : Rg 448 m0 st3.data ((.rsp, 8) :: sv) := .back hs3 hsp3 (by decide) hr2.2.2.2
  have fwd : ∀ {o n v : Nat}, o + n ≤ 448 → firstOverlap 0 o n w61.S0.mem = none →
      (∀ w ∈ [(8, 24), (232, 16), (232 + 56, 1)], o + n ≤ w.1 ∨ w.1 + w.2 ≤ o) → Fw 448 m0 st1.data o n v →
      Fw 448 m0 st3.data o n v := fun ho hc hd hw ↦ keep3 _ _ _ ho hd (fw_leaf hE hm (by omega) hc hw)
  have tag3 := fwd (by decide) (by decide +kernel) (by decide) tag1
  -- the tag of the second result
  obtain ⟨v2, hv2, hn2⟩ : ∃ v, Fw 448 m0 st3.data 8 1 v ∧ (v = 255 →
      ¬ PathOrd m0.dmem (reg m0 .rdx + BitVec.ofNat 64 s') ((reg m0 .rcx).toNat - s')) := by
    rcases res3 with ⟨h3, h4⟩ | ⟨_, _, _, _, _, _, _, hi, _⟩
    · exact ⟨255, h3, fun _ ↦ h4⟩
    · exact ⟨_, hi.tag, fun h5 ↦ absurd hi.le (by omega)⟩
  obtain ⟨v1, hv1, hn1⟩ : ∃ v, Fw 448 m0 st3.data 64 1 v ∧ (v ≠ 255 → Fw 448 m0 st1.data 64 1 v) := by
    rcases res1 with ⟨h3, -⟩ | ⟨_, _, _, _, _, _, _, hi, _⟩
    · exact ⟨255, fwd (by decide) (by decide +kernel) (by decide) h3, fun _ ↦ h3⟩
    · exact ⟨_, fwd (by decide) (by decide +kernel) (by decide) hi.tag, fun _ ↦ hi.tag⟩
  have done : v2 = 255 → PathOrd m0.dmem (reg m0 .rdx) (reg m0 .rcx).toNat →
      PathOrd m0.dmem (reg m0 .rdi) (reg m0 .rsi).toNat := fun h3 h4 ↦ (hinv h4).resolve_right (hn2 h3)
  have e1 : ∀ {E : Env}, EnvOf E st3.data (regsOf 448 m0 [] []) →
      (SBool.cmp .eq .W8 (.load 0 64 1) (.lit 18446744073709551615)).eval E = decide (v1 = 255) := fun hE ↦
    tag_val (by rw [(fw_load hE hv1).2]; exact Nat.mod_eq_of_lt (fw_load hE hv1).1)
  have e2 : ∀ {E : Env}, EnvOf E st3.data (regsOf 448 m0 [] []) →
      (SBool.cmp .eq .W8 (.un (.zext .W8) .W32 (.load 0 8 1)) (.lit 18446744073709551615)).eval E = decide (v2 = 255) :=
    fun hE ↦ tag_val (by rw [zext_val (fw_load hE hv2).2 (fw_load hE hv2).1]; exact Nat.mod_eq_of_lt (fw_load hE hv2).1)
  refine fwalk hp F hI3 hr3 w64 81 (by decide +kernel) (hpc3.trans hpc2.2) trivial
    ⟨fun E st4 hE hm _ hpc4 hI4 ↦ ?_, fun E st4 hE hm hc4 hpc4 hI4 ↦ ?_, fun E st4 hE hm hc4 hpc4 hI4 ↦ ?_, trivial⟩
  · -- nothing left of `p`: AL is whether nothing is left of `q`
    have key : ∀ {x y : Sym}, reg st4.data .rax = (Sym.bin .merge .W8 x (.ite (.not (.cmp .eq .W8
        (.ite (.cmp .eq .W8 (.un (.zext .W8) .W32 (.load 0 8 1)) (.lit 18446744073709551615)) y (.lit 2)) (.lit 2)))
        (.lit 1) (.lit 0))).eval E →
        (reg st4.data .rax).toNat % 2 ^ 8 ≤ 1 ∧ ((reg st4.data .rax).toNat % 2 ^ 8 = 1 → v2 = 255) := fun {x y} hx ↦ by
      rw [hx, set_val]
      refine ⟨by split <;> omega, fun h3 ↦ Classical.byContradiction fun h4 ↦ ?_⟩
      have h5 : ((Sym.ite (.cmp .eq .W8 (.un (.zext .W8) .W32 (.load 0 8 1)) (.lit 18446744073709551615)) y
          (.lit 2)).eval E).toNat % 2 ^ 8 = 2 := by
        show (if (SBool.cmp .eq .W8 (.un (.zext .W8) .W32 (.load 0 8 1)) (.lit 18446744073709551615)).eval E then
          y.eval E else (Sym.lit 2).eval E).toNat % 2 ^ 8 = 2
        rw [e2 hE, decide_eq_false h4]
        rfl
      have h6 : (SBool.not (.cmp .eq .W8 (.ite (.cmp .eq .W8 (.un (.zext .W8) .W32 (.load 0 8 1))
          (.lit 18446744073709551615)) y (.lit 2)) (.lit 2))).eval E = false :=
        congrArg (!·) (byte_eq (c := 2) h5 (by decide))
      rw [h6] at h3
      exact absurd h3 (by decide)
    obtain ⟨h3, h4⟩ := key (hm.regs .rax _ rfl)
    exact ret hI3 hE hm hI4 (by decide +kernel) hpc4 rfl h3 fun h5 ↦ done (h4 h5)
  · -- nothing left of `q`
    have h3 := of_decide_eq_true ((e2 hE).symm.trans hc4.1)
    have key : ∀ {x : Sym} {c : SBool}, reg st4.data .rax = (Sym.bin .merge .W8 x (.ite c (.lit 1) (.lit 0))).eval E →
        (reg st4.data .rax).toNat % 2 ^ 8 ≤ 1 := fun hx ↦ by
      rw [hx, set_val]
      split <;> omega
    exact ret hI3 hE hm hI4 (by decide +kernel) hpc4 rfl (key (hm.regs .rax _ rfl)) fun _ ↦ done h3
  · -- a component of each
    have h3 := of_decide_eq_false ((e2 hE).symm.trans hc4.1)
    have h4 := of_decide_eq_false ((e1 hE).symm.trans hc4.2.1)
    rcases res1 with ⟨h5, -⟩ | ⟨s1, u1, j1, l1, hlt, cp1, pp1, i1, -⟩
    · exact absurd (word_uniq (hn1 h4) h5) h4
    rcases res3 with ⟨h5, -⟩ | ⟨s2, u2, j2, l2, -, cq3, pq3, i2, ho⟩
    · exact absurd (word_uniq hv2 h5) h3
    have i1' : Item 448 m0 st3.data 64 (reg m0 .rdi) (reg m0 .rsi).toNat u1 j1 l1 :=
      ⟨i1.ge, i1.le, fwd (by decide) (by decide +kernel) (by decide) i1.tag,
        fun h9 ↦ fwd (by decide) (by decide +kernel) (by decide) (i1.ptr h9),
        fun h9 ↦ fwd (by decide) (by decide +kernel) (by decide) (i1.len h9), i1.part⟩
    have T3 : Its m0 st3.data s1 2 h1 s2 2 h2 :=
      ⟨⟨fwd (by decide) (by decide +kernel) (by decide) cp1.ptr, fwd (by decide) (by decide +kernel) (by decide)
        cp1.len,
        fwd (by decide) (by decide +kernel) (by decide) cp1.front, fwd (by decide) (by decide +kernel) (by decide)
          cp1.back,
        fwd (by decide) (by decide +kernel) (by decide) cp1.root⟩, cq3, pp1, pq3, tag3⟩
    have T4 := T3.leaf hE hm (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have hr4 : Rg 448 m0 st4.data ((.rsp, 0) :: (.rdi, 120) :: (.rsi, 176) :: sv) := .leaf hE hm (by decide +kernel)
    refine eq_call hH.eq F hI4 nk hH.stk h.df (by decide) (base ⟨hr4.1, trivial⟩) hr4.2.1 hr4.2.2.1 (by decide) (by decide) h.p h.q
        h.slot
      h.got (i1'.copy hE hm (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (i2.copy hE hm (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)) hpc4.1
      fun st5 hpc5 hsp5 hI5 hs5 keep5 res5 ↦ ?_
    have T5 : Its m0 st5.data s1 2 h1 s2 2 h2 :=
      ⟨⟨keep5 _ _ _ (by decide) T4.cp.ptr, keep5 _ _ _ (by decide) T4.cp.len, keep5 _ _ _ (by decide) T4.cp.front,
        keep5 _ _ _ (by decide) T4.cp.back, keep5 _ _ _ (by decide) T4.cp.root⟩,
        ⟨keep5 _ _ _ (by decide) T4.cq.ptr, keep5 _ _ _ (by decide) T4.cq.len, keep5 _ _ _ (by decide) T4.cq.front,
          keep5 _ _ _ (by decide) T4.cq.back, keep5 _ _ _ (by decide) T4.cq.root⟩, T4.pp, T4.pq,
        keep5 _ _ _ (by decide) T4.tag⟩
    refine after_eq hp F hI5 (hpc5.trans hpc4.2) (.back hs5 hsp5 (by decide) hr4.2.2.2) T5
      fun st6 h6 hI6 T6 hr6 hpc6 hret6 ↦
        ih ((reg m0 .rsi).toNat - s1) (by have := pp1.le; omega) s1 2 h1 s2 2 h2 st6 (Nat.le_refl _) hI6 T6 hr6
          (fun h7 ↦ ?_) hpc6 hret6
    rcases hinv h7 with h8 | h8
    · exact .inl h8
    rcases ho h8 with h9 | ⟨h9, h10⟩
    · exact .inr h9
    · exact .inl (res5.resolve_left h6 h9 h10)

/-- **From the entry to the first call.** -/
theorem starts_mem (hH : Hyp S S') (hp : NativeRustcX64.Placed code k) (hk : Kraken.label! startsWithLabel = Host.addrOf k)
    (h : TwoPre S m0) : Eventually (step1 Host.exe) (Goal S m0) ⟨m0, Kraken.label! startsWithLabel⟩ := by
  have F0 : Fn S 448 448 NoG [] m0 :=
    ⟨h.stk, Nat.le_trans (Nat.le_add_right _ _) hH.stk, Nat.le_refl _, fun _ h ↦ (nomatch h), fun _ h ↦ h.elim⟩
  have F : Fn S 448 400 NoG rs m0 := F0.re (by decide) (by decide)
  have rest : ∀ st', st'.pc = Host.addrOf (k + 25) → In S 448 NoG rs [] m0 st'.data → At25 448 .r14 m0 st'.data →
      Eventually (step1 Host.exe) (Goal S m0) st' := fun st' hpc hI h25 ↦ by
    refine fwalk hp F hI h25.rg w25 61 (by decide +kernel) hpc trivial
      ⟨fun E st2 hE hm _ hpc2 hI2 ↦ ?_, fun _ _ _ _ hc _ _ ↦ ?_, trivial⟩
    · obtain ⟨h1, h2, hT, -⟩ := Two.begin h25 hE hm (c := 336) (c' := 232) (by decide) (by decide +kernel)
      refine rounds hH hp F h _ 0 1 h1 0 1 h2 st2 (Nat.le_refl _) hI2 hT (.leaf hE hm (by decide +kernel))
        (fun h3 ↦ .inr ?_) hpc2.1 hpc2.2
      rw [show reg m0 .rdx + BitVec.ofNat 64 0 = reg m0 .rdx from BitVec.add_zero _]
      exact h3
    · exact absurd ((tag_val (lo_merge.trans (lit_lo (c := 255) (by decide)))).symm.trans hc.1) (by decide)
  have e0 : ∀ {x : BitVec 64}, x.toNat = 0 → x = 0#64 := fun hx ↦ eq_ofNat hx
  rcases Nat.eq_zero_or_pos (reg m0 .rsi).toNat with hn | hn <;>
    rcases Nat.eq_zero_or_pos (reg m0 .rcx).toNat with hn' | hn'
  · exact entry_walk hp F0 h hk (by decide) false false (e0 hn) (e0 hn') wE00 (by decide +kernel) (by decide +kernel)
      rest
  · exact entry_walk hp F0 h hk (by decide) false true (e0 hn) hn' wE01 (by decide +kernel) (by decide +kernel) rest
  · exact entry_walk hp F0 h hk (by decide) true false hn (e0 hn') wE10 (by decide +kernel) (by decide +kernel) rest
  · exact entry_walk hp F0 h hk (by decide) true true hn hn' wE11 (by decide +kernel) (by decide +kernel) rest

/-- **`Path::_starts_with` meets its contract**, from those of `next` and `eq`. -/
theorem starts_with_spec (hH : Hyp S S') (hp : NativeRustcX64.Placed code k) (hk : Kraken.label! startsWithLabel = Host.addrOf k)
    (rt : Runtime) : StartsWithSpec rt S := fun _ _ h ↦
  Eventually.mono (starts_mem hH hp hk (.of h)) fun _ hs ↦
    hs.imp_left fun ⟨a, b, e, h1, h2⟩ ↦ ⟨a, b, eff_noG h e, h1, h2⟩

end

end

#guard_axioms starts_with_spec

end ProverAsm.Runtime.Topo.StartsWith
