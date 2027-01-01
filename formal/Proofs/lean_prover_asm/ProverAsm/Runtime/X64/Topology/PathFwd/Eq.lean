module

public import ProverAsm.Runtime.X64.BcmpDf
public import ProverAsm.Runtime.X64.Topology.PathFwd.Kit
public import ProverAsm.Runtime.X64.Topology.PathFwd.Contract
public import ProverAsm.Runtime.X64.Topology.PathFwd.EqWalks
public import Elf.X64.Frame
public import ProverAsm.Heavy
public import ProverAsm.Runtime.X64.CallRule
import all ProverAsm.Runtime.X64.Topology.PathFwd.EqWalks
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `<Component as PartialEq>::eq` meets its contract

One walk to the return or to `bcmp`, for two names of one length, and one after it. The compiler compares the tags `t`
as `t - 5` (`0` for a prefix), which `kind` evaluates for the tags `6` to `9`.
-/

namespace ProverAsm.Runtime.Topo.ComponentEq

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverAsm.Runtime.Topo.PathBack hiding NextPre NextG
open ProverAsm.Runtime.Topo.PathFwd
open ProverX64V3Clmul.Runtime.PathComponentEq (code jumpTargets)

@[expose] public section

/-- The registers that the function saves, by their place in the frame. -/
def rs : List (Nat × Reg64) := [(8, .rbx), (16, .r14), (24, .rbp)]

/-- The callee-saved registers it never uses. -/
def kp : List Reg64 := [.r12, .r13, .r15]

/-- What it reads: the two components and `bcmp`'s GOT slot. -/
def Rs [Kraken.Labels] (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(reg m0 .rdi, 24), (reg m0 .rsi, 24), (gotAddr "bcmp", 8)]

/-- A component's kind: `0` for a prefix, or its tag less `5`. -/
def knd (a : Sym) : Sym :=
  .ite (.cmp .ult .W64 a (.lit 6)) (.lit 0) (.bin .add .W64 a (.lit 18446744073709551611))

/-- A component's tag. -/
def tg (r : Nat) : Sym := .un (.zext .W8) .W32 (.load r 0 1)

end

public section

section
variable [Kraken.Labels] {env : Env} {a : Sym} {t : Nat}

theorem kind (h : (a.eval env).toNat = t) (h6 : 6 ≤ t) (h9 : t ≤ 9) : ((knd a).eval env).toNat = t - 5 := by
  have c := ult_val (env := env) (w := .W64) (a := a) (b := .lit 6) (w64 h) (w64 (lit_toNat (by decide)))
  show (if (SBool.cmp .ult .W64 a (.lit 6)).eval env then (Sym.lit 0).eval env else
    (Sym.bin .add .W64 a (.lit 18446744073709551611)).eval env).toNat = t - 5
  rw [c, ite_eq_right (by simpa using h6), add64, BitVec.toNat_add, h, lit_toNat (by decide)]
  omega

omit [Kraken.Labels] in
theorem low_and_self (x : BitVec 64) : low .W32 (BinOp.apply .and .W32 x x) = low .W32 x :=
  (low_ext .W32 _).trans (BitVec.and_self)

end

/-- Equal byte strings have equal bytes. -/
theorem bytes_bts {d : DataMem} {a b : BitVec 64} {n i : Nat}
    (h : NativeRustcX64.bytesOf d a n = NativeRustcX64.bytesOf d b n) (hi : i < n) : bts d a i = bts d b i := by
  unfold NativeRustcX64.bytesOf at h
  have h1 := congrArg (·[i]?) h
  have h2 : (d.get? (a + BitVec.ofNat 64 i)).getD 0 = (d.get? (b + BitVec.ofNat 64 i)).getD 0 := by
    simpa [List.getElem?_map, List.getElem?_range hi] using h1
  exact congrArg UInt8.toNat h2

section
variable [Host] {S S0 k t t' l l' : Nat} {q q' : BitVec 64} {m0 : MachineData} {st : MachineState}

/-- A return before `bcmp`, which popped nothing. -/
theorem early (F : Fn S 32 32 NoG [] m0) (hd : m0.df = false) {E : Env} {L : SState}
    (hE : EnvOf E m0 (regsOf 32 m0 [] (Rs m0))) (hm : Match E L st.data) (hI : In S 32 NoG [] kp m0 st.data)
    (hx : exitChk L 32 [] [.rbx, .rbp, .r12, .r13, .r14, .r15] = true)
    (hpc : st.pc = Int64.ofBitVec ((Sym.load 0 32 8).eval E)) :
    st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ MemEff S NoG m0 st.data := by
  refine In.done (kp := [.rbx, .rbp, .r12, .r13, .r14, .r15]) (.start F hd) hE hm
    ⟨hI.kept, hI.same, hI.ret, fun _ h ↦ (nomatch h), fun r hr ↦ hE.keepR hm ?_, hI.df⟩ hx hpc
  have h1 := hx
  simp only [exitChk, Bool.and_eq_true] at h1
  exact beq_iff_eq.mp (List.all_eq_true.mp h1.1.2 r hr)

/-- **After `bcmp`.** -/
theorem back (hp : NativeRustcX64.Placed code k) (F : Fn S 32 8 NoG rs m0) (hI : In S 32 NoG rs kp m0 st.data)
    (hpc : st.pc = Host.addrOf (k + 29)) (hsp : reg st.data .rsp = fr 32 m0 + BitVec.ofNat 64 8) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      MemEff S NoG m0 st'.data ∧ ((reg st'.data .rax).toNat % 2 ^ 8 = 0 ∨ (reg st.data .rax).setWidth 32 = 0)) st := by
  refine In.walk hp F hI [] [] (fun _ h ↦ nomatch h) .nil (fun _ h ↦ nomatch h) wBack 0 [] (by decide +kernel)
    ⟨rfl, trivial⟩ rfl hpc (fun E hE ↦ ⟨hsp.trans (hE.ptr (r := 0) rfl rfl).symm, trivial⟩) (fun _ _ ↦ trivial)
    (fun _ _ _ hw ↦ nomatch hw) (fun _ _ _ hq ↦ absurd hq inLim_nil) fun lf hlf E st' hE hh hI' _ ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm, -, hpc'⟩ := hh
  obtain ⟨a, b, c⟩ := hI.done hE hm hI' (by decide +kernel) hpc'
  refine .done _ ⟨a, b, c, ?_⟩
  have hax : (reg st'.data .rax).toNat % 2 ^ 8 = ((Sym.ite (.cmp .eq .W32 (.bin .and .W32 (.reg .rax) (.reg .rax))
      (.lit 0)) (.lit 1) (.lit 0)).eval E).toNat % 2 ^ 8 :=
    (congrArg (·.toNat % 2 ^ 8) (hm.regs .rax _ rfl)).trans lo_merge
  cases hc : (SBool.cmp .eq .W32 (.bin .and .W32 (.reg .rax) (.reg .rax)) (.lit 0)).eval E with
  | false =>
    refine .inl (hax.trans ?_)
    show (if (SBool.cmp .eq .W32 (.bin .and .W32 (.reg .rax) (.reg .rax)) (.lit 0)).eval E then (Sym.lit 1).eval E
      else (Sym.lit 0).eval E).toNat % 2 ^ 8 = 0
    rw [hc]
    rfl
  | true =>
    have h1 : low .W32 (BinOp.apply .and .W32 (E.regs .rax) (E.regs .rax)) = low .W32 (BitVec.ofNat 64 0) :=
      of_decide_eq_true hc
    rw [low_and_self, hE.reg] at h1
    exact .inr h1

/-- **`<Component as PartialEq>::eq` meets its contract.** The direction flag is clear at both ends
of the call of `bcmp`. -/
theorem eq_spec (hp : NativeRustcX64.Placed code k) (hk : Kraken.label! eqLabel = Host.addrOf k) (hb : BcmpSpecDf S0)
    (hS : 32 + S0 ≤ S) : EqSpec S := by
  intro t t' q q' l l' m0 h
  have F : Fn S 32 32 NoG [] m0 :=
    ⟨h.stk, Nat.le_trans (Nat.le_add_right _ _) hS, Nat.le_refl _, fun _ h ↦ (nomatch h), fun _ h ↦ h.elim⟩
  have F' : Fn S 32 8 NoG rs m0 := F.re (by decide) (by decide)
  have z : ∀ x : BitVec 64, x + BitVec.ofNat 64 0 = x := fun x ↦ BitVec.add_zero x
  refine In.walk (kp := kp) hp F (st := ⟨m0, _⟩) (.start F h.df.df) [] (Rs m0) (fun r hr ↦ ?_) .nil (fun _ h ↦ nomatch h)
      wEntry 29 []
    (by decide +kernel) ⟨rfl, rfl, rfl, rfl, trivial⟩ rfl hk
    (fun E hE ↦ ⟨((hE.ptr (r := 0) (o := 32) rfl rfl).trans fr_top).symm, (hE.ptr0 (r := 1) rfl).symm,
      (hE.ptr0 (r := 2) rfl).symm, trivial⟩)
    (fun E hE ↦ ⟨alias_at hE (r := 3) rfl rfl, trivial⟩) (fun E hE w hw ↦ ?_)
    (fun _ _ _ hq ↦ absurd hq inLim_nil) fun lf hlf E st' hE hh hI _ ↦ ?_
  · simp only [Rs, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨h.a.off, Nat.succ_pos _⟩
    · exact ⟨h.b.off, Nat.succ_pos _⟩
    · exact ⟨h.slot, Nat.succ_pos _⟩
  · rw [List.mem_singleton] at hw
    subst hw
    show ∀ i < 8, E.mem0.get? (E.base 3 + BitVec.ofNat 64 (0 + i)) =
      some (byteOf (Kraken.label! "bcmp").toBitVec i)
    rw [hE.base (r := 3) rfl, hE.mem]
    exact WordAt.bytes (by rw [z]; exact h.got)
  obtain ⟨hm, hc, hpc⟩ := hh
  have v1 : ((tg 1).eval E).toNat = t :=
    zext_val (hE.loadN (r := 1) (o := 0) rfl (by rw [z]; exact h.a.tag) (by have := h.a.le; omega))
      (by have := h.a.le; omega)
  have v2 : ((tg 2).eval E).toNat = t' :=
    zext_val (hE.loadN (r := 2) (o := 0) rfl (by rw [z]; exact h.b.tag) (by have := h.b.le; omega))
      (by have := h.b.le; omega)
  have k1 := kind v1 h.a.ge h.a.le
  have k2 := kind v2 h.b.ge h.b.le
  have a6 := h.a.ge
  have a9 := h.a.le
  have b6 := h.b.ge
  have tags : (SBool.cmp .eq .W64 (knd (tg 1)) (knd (tg 2))).eval E = true → t = t' := fun hc ↦ by
    have := of_decide_eq_true ((eq_val (w64 k1) (w64 k2)).symm.trans hc)
    omega
  have name : (SBool.cmp .eq .W32 (knd (tg 1)) (.lit 4)).eval E = decide (t - 5 = 4) :=
    eq_val (w := .W32) (by rw [k1]; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (by omega : t - 5 ≤ 4) (by decide)))
      (by rw [lit_toNat (by decide)]; decide)
  have al0 : ∀ {L : SState}, Match E L st'.data → L.reg .rax = some (.lit 0) → (reg st'.data .rax).toNat % 2 ^ 8 = 0 :=
    fun hm h0 ↦ (congrArg (·.toNat % 2 ^ 8) (hm.regs .rax _ h0)).trans (lit_lo (by decide))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl | rfl | rfl
  · -- other kinds
    obtain ⟨a, b, c⟩ := early F h.df.df hE hm hI (by decide +kernel) hpc
    exact .done _ ⟨a, b, c, .inl (al0 hm rfl)⟩
  · -- prefixes: no
    have h1 := of_decide_eq_true ((zero64 k1).symm.trans hc.1)
    omega
  · -- one kind, no name
    obtain ⟨a, b, c⟩ := early F h.df.df hE hm hI (by decide +kernel) hpc
    have h1 := of_decide_eq_false (name.symm.trans (nott hc.1))
    exact .done _ ⟨a, b, c, .inr ⟨tags (notf hc.2.2.1), fun h9 ↦ absurd (h9 ▸ rfl) h1⟩⟩
  · -- names of other lengths
    obtain ⟨a, b, c⟩ := early F h.df.df hE hm hI (by decide +kernel) hpc
    exact .done _ ⟨a, b, c, .inl (al0 hm rfl)⟩
  · -- names of one length: `bcmp`
    have ht := tags (notf hc.2.2.2.1)
    have h1 := of_decide_eq_true (name.symm.trans (notf hc.2.1))
    have t9 : t = 9 := by omega
    have t9' : t' = 9 := ht ▸ t9
    have ll := word_lt (h.a.len t9)
    have ll' := word_lt (h.b.len t9')
    have vl : ((Sym.load 1 16 8).eval E).toNat = l := hE.loadN (r := 1) rfl (h.a.len t9) ll
    have hl : l = l' := of_decide_eq_true ((eq_val (w64 vl)
      (w64 (hE.loadN (r := 2) rfl (h.b.len t9') ll'))).symm.trans (notf hc.1))
    have rdi : reg st'.data .rdi = q :=
      (hm.regs .rdi _ rfl).trans ((hE.load (r := 1) rfl (h.a.ptr t9)).trans (ofNat_num q))
    have rsi : reg st'.data .rsi = q' :=
      (hm.regs .rsi _ rfl).trans ((hE.load (r := 2) rfl (h.b.ptr t9')).trans (ofNat_num q'))
    have rdx : (reg st'.data .rdx).toNat = l := (congrArg BitVec.toNat (hm.regs .rdx _ rfl)).trans vl
    have rsp : rspOf st'.data = fr 32 m0 := (hm.regs .rsp _ rfl).trans (hE.ptr0 (r := 0) rfl)
    have hI1 := hI.save (rs := rs) (saves_written hE hm (by decide +kernel) (by decide))
    have oa := hI1.off F' rsp hS (h.a.name t9)
    have ob := hI1.off F' rsp hS (hl ▸ h.b.name t9')
    have pre : BcmpPre S0 st'.data := by
      unfold BcmpPre
      rw [rdi, rsi, rdx]
      exact ⟨hI1.stack F' rsp hS, oa.1, ob.1, oa.2.1, ob.2.1⟩
    refine Eventually.bind (hb.call_keeps hpc.1 pre (by call_rule hI1.df)) fun st2 ⟨⟨hpc2, hsp2, hv, hs2, hsv2⟩, hd2⟩ ↦ ?_
    have hI2 : In S 32 NoG rs kp m0 st2.data := hI1.call F' rsp hS (G' := NoG)
      ⟨hsv2, hd2.trans hI1.df, fun p hp ↦ hs2 p fun h' ↦ hp (.inl h')⟩ (fun _ h' ↦ h'.elim) (by decide)
    refine Eventually.mono (back hp F' hI2 (hpc2.trans hpc.2) (hsp2.trans (by rw [rsp]))) fun st3 ⟨a, b, c, d⟩ ↦
      ⟨a, b, c, d.imp id fun hz ↦ ⟨ht, fun _ ↦ ⟨hl, fun i hi ↦ ?_⟩⟩⟩
    have h2 := hv.mp hz
    rw [rdi, rsi, rdx] at h2
    have h3 := bytes_bts h2 hi
    have g1 := hI1.get F' (h.a.name t9) hi id
    have g2 := hI1.get F' (hl ▸ h.b.name t9') hi id
    unfold bts bt at h3 ⊢
    rwa [g1, g2] at h3

end

end

#guard_axioms eq_spec

end ProverAsm.Runtime.Topo.ComponentEq
