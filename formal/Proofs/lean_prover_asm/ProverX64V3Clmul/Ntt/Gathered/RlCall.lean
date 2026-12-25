module

public import ProverX64V3Clmul.Ntt.Gathered.Layers
public import ProverX64V3Clmul.Ntt.Gathered.Walks

/-!
# `GatheredPass::run`'s task closure: the four calls of `run_layers`

`Ok.rlCall`: from a call leaf whose arguments `rlB` checks, on block `b`'s group in the lines at word `o` (from the
group at word `os`, or in place), the next cut holds the claim with the buffer's group the pass's layers, any other
group of the lines as it was; or a stop.
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open LeanVM.Parameters ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt (RtIn)
open ProverX64V3Clmul.Ntt.Deep (RunLayersSpecD wordsKs length_wordsKs)
open ProverX64V3Clmul.Ntt.HandOver (inRange_base inRange_add' inRange_one)

set_option Elab.async false

/-- A number as a 64-bit word. -/
local notation "w64 " n:max => BitVec.ofNat 64 n

public section

/-- The frame's word a leaf holds. -/
theorem wordB_spec [Kraken.Labels] {S : SState} {o : Nat} {v : Sym} (h : wordB S o v = true) :
    ∀ u < 8, findWrite 0 (o + u) S.mem = some (v, u) := fun u hu ↦ by
  have := List.all_eq_true.mp h u (List.mem_range.mpr hu)
  exact beq_iff_eq.mp this

namespace GCtx

variable {x : GCtx}

theorem off_zero (a : BitVec 64) : Commit.off a (8 * 0) = a := BitVec.add_zero a

/-- A group moves to memory that agrees on its bytes. -/
theorem Grp.of_agree {w b : Nat} {r s : Nat → Nat} {F : ProverAsm.Model.Ntt.Buf} {a : BitVec 64} {d d' : DataMem}
    (h : x.Grp w r s F b a d) (hag : ∀ i < 8 * (2 ^ x.gp.g * w), d'.get? (a + w64 i) = d.get? (a + w64 i)) :
    x.Grp w r s F b a d' := by
  intro i hi j hj u hu
  have hu8 : u < 8 := by simpa [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes] using hu
  have := Nat.mul_le_mul_right w (show i + 1 ≤ 2 ^ x.gp.g from hi)
  rw [Nat.succ_mul] at this
  have h1 := h i hi j hj u hu
  rw [off_add] at h1 ⊢
  rw [hag _ (by omega)]
  exact h1

variable [Host] (hx : x.Ok)
include hx

/-- **A call of `run_layers` on a group.** -/
theorem Ok.rlCall (hrl : RunLayersSpecD x.Sr) {D : Nat → Nat → Prop} {l : BitVec 64 × Nat} {len : Nat} {k : Nat}
    {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH A P g st) (hAr : A.rs = rsG) (hg : x.Gh g) (hGv : x.Gv l g)
    (hrun : x.RunG D l len busy st.data)
    {S : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call runLayersLabel i)) {σ : List (Nat × Sym)}
    (hok : callB σ A B i S = true) {a n bS : Sym} {src : Option (Sym × Sym)} (harg : rlB S a n bS src = true)
    {b o : Nat} (hb : b < x.hiB) (hle : o + x.group ≤ 8 * len)
    (ea : a.eval (A.envAt k g st.data) = Commit.off l.1 (8 * o)) (en : n.eval (A.envAt k g st.data) = w64 x.group)
    (eb : bS.eval (A.envAt k g st.data) = w64 b) {os : Option Nat}
    (hsrc : ∀ o' ∈ os, o' + x.group ≤ o ∧ ∃ p m, src = some (p, m) ∧
      p.eval (A.envAt k g st.data) = Commit.off l.1 (8 * o') ∧ m.eval (A.envAt k g st.data) = w64 x.group)
    (hno : os = none → src = none) {r s : Nat → Nat} (hr : ∀ j, r j < x.gp.step)
    (hin : x.Grp x.width r s x.G0 b (Commit.off l.1 (8 * os.getD o)) st.data.dmem)
    (hP : x.Gh (gOf σ (A.envAt k g st.data)) → ∀ d, x.RunG D l len busy d →
      x.Grp x.width r s x.LG b (Commit.off l.1 (8 * o)) d.dmem →
      (∀ (o' : Nat) (r' s' : Nat → Nat) (F : ProverAsm.Model.Ntt.Buf) (b' : Nat), o' + x.group ≤ o →
        x.Grp x.width r' s' F b' (Commit.off l.1 (8 * o')) st.data.dmem →
        x.Grp x.width r' s' F b' (Commit.off l.1 (8 * o')) d.dmem) →
      P' (gOf σ (A.envAt k g st.data)) d) :
    Eventually (step1 Host.exe) (fun s ↦ (∃ g', At2 k x.m0 fsz x.Out NoH B P' g' s) ∨ AtStop s) st1 := by
  let env := A.envAt k g st.data
  have hgl := hx.group_le; have hg0 := hx.group_pos; have hlen := hx.len_le; have hsr := hx.sr
  have L : x.Ld env := hx.ld hAr hg hrun
  have hwi : writesWithin S [(0, 0, 560)] = true := by
    unfold callB at hok
    rw [Bool.and_eq_true] at hok
    exact wi_call hok.1
  simp only [rlB, Bool.and_eq_true, beq_iff_eq] at harg
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := harg
  have l80 : env.load 4 80 8 = w64 x.gp.layer := L.pass (80, x.gp.layer) (List.mem_of_getElem? (i := 4) rfl)
  have l88 : env.load 4 88 8 = w64 x.gp.g := L.pass (88, x.gp.g) (List.mem_of_getElem? (i := 5) rfl)
  have l144 : env.load 4 144 8 = w64 x.width := L.pass (144, x.width) (List.mem_of_getElem? (i := 12) rfl)
  have hreg0 : env.regions[0]? = some (x.fb, 568) := by
    rw [show env.regions = A.regions g from rfl, regions_rsG hAr hg]; rfl
  have e0 : env.base 0 = x.fb := Env.base_eq (n := 568) hreg0
  have hrsp : rspOf st1.data = x.fb := (hm.regs .rsp _ h1).trans (by
    show env.base 0 + BitVec.ofInt 64 0 = _; rw [e0]; exact BitVec.add_zero _)
  have hlay := hx.gpOk.layer_g; have hdim := hx.geo.dim.2
  have hb64 := hx.blk64 (Nat.le_of_lt hb)
  have word : ∀ {o : Nat} {v : Sym} {m : Nat}, wordB S o v = true → o + 8 ≤ 568 → v.eval env = w64 m → m < 2 ^ 64 →
      wordOf st1.data.dmem (x.fb + w64 o) 8 = m := fun hw ho hv hm' ↦ by
    rw [ProverAsm.Commit.X64.RunLayers.word_write hm hreg0 ho (wordB_spec hw), hv, toNat_n hm']
  have hsame : ∀ p, InRange (lineBlock l).1 (lineBlock l).2 p → st1.data.dmem.get? p = st.data.dmem.get? p := fun p hp ↦
    hm.sameOutside_within hA.wf hwi p fun hw ↦
      hx.stack_rtMem (hx.scratch_ret (hx.lim_stack hAr hg (by decide) hw)) (hx.line_rt hrun.rtIn hp).1
  have hsegG : ∀ {o' : Nat} {w : Nat} {r' s' : Nat → Nat} {F : ProverAsm.Model.Ntt.Buf} {b' : Nat}, w = x.width →
      o' + x.group ≤ 8 * len → x.Grp w r' s' F b' (Commit.off l.1 (8 * o')) st.data.dmem →
      x.Grp w r' s' F b' (Commit.off l.1 (8 * o')) st1.data.dmem := fun {o' w r' s' F b'} hw hle' h ↦ by
    subst hw
    exact h.of_agree fun i hi ↦ hsame _ ((hx.seg hrun.rtIn hg0 hle').2.2.2.2 i hi)
  have hosle : os.getD o + x.group ≤ 8 * len := by
    rcases os with _ | o'
    · exact hle
    · have := (hsrc o' rfl).1
      show o' + _ ≤ _
      omega
  have hspec := hrl (x.rlA st1.data.dmem (Commit.off l.1 (8 * o)) (os.map fun o' ↦ Commit.off l.1 (8 * o')) x.width b)
  refine hx.calleeB (D' := D) hA hg hrun hm hpc hok (n := 560) (Sm := x.Sr) (by decide) hsr hrsp hspec (fun hrun1 ↦ ?_)
    (T := fun p ↦ InRange (Commit.off l.1 (8 * o)) (8 * x.group) p) (fun p hp ↦ ?_) fun d hq hrun1 ↦ ?_
  · refine hx.rl_pre hrun1 hrsp hb hle (src := os) (fun o' ho' ↦ ?_) (fun hn ↦ ?_)
      ((hm.regs .rdi _ h2).trans hGv.1) ((hm.regs .rsi _ h3).trans ea) ((hm.regs .rdx _ h4).trans en)
      ((hm.regs .r9 _ h6).trans (by
        show BinOp.apply .add .W64 (env.load 4 80 8) (env.load 4 88 8) = _
        rw [l80, l88, add_n]))
      (word h7 (by decide) l144 (by have := width_le (x := x); omega))
      (word h8 (by decide) l80 (by omega)) (word h9 (by decide) l80 (by omega)) (word h10 (by decide) eb hb64)
      (word h11 (by decide) (m := 0) rfl (by decide))
    · obtain ⟨h12, p, m, rfl, ep, em⟩ := hsrc o' ho'
      simp only [Bool.and_eq_true, beq_iff_eq] at h5
      exact ⟨h12, (hm.regs .rcx _ h5.1).trans ep, (hm.regs .r8 _ h5.2).trans em⟩
    · rw [hno hn] at h5
      exact (hm.regs .rcx _ (beq_iff_eq.mp h5)).trans rfl
  · obtain ⟨e, hi⟩ := inRange_base hp
    rw [← e]
    exact .inl ((hx.seg hrun.rtIn hg0 hle).2.2.2.2 _ hi)
  · obtain ⟨hpost, hdf⟩ := hq
    have hso : SameOutside st1.data.dmem d.dmem
        (fun p ↦ InRange (Commit.off l.1 (8 * o)) (8 * x.group) p ∨ scratch st1.data x.Sr p) := by
      refine hpost.2.1.mono fun p hp ↦ hp.imp_left fun h ↦ ?_
      have h' : InRange (Commit.off l.1 (8 * o))
        (8 * (wordsKs st1.data.dmem (Commit.off l.1 (8 * o)) (2 ^ x.gp.g * x.width)).length) p := h
      rwa [length_wordsKs] at h'
    have hrsp' : rspOf st1.data = rspOf x.m0 - w64 560 := hrsp
    have hin1 := hsegG rfl hosle hin
    refine ⟨hso, hpost.2.2, hdf, fun hw ↦ hw.of_agree fun p hp ↦ hso p fun h ↦ ?_, fun hgo hr2 ↦
      hP hgo d hr2 (hx.rl_post rfl hb hr hpost (by rw [Option.getD_map]; exact hin1)) fun o' r' s' F b' ho' hG ↦
        (hsegG rfl (by omega) hG).of_agree fun i hi ↦ hso _ fun h ↦ ?_⟩
    · rcases h with h | h
      · obtain ⟨e, hi⟩ := inRange_base h
        rw [← e] at hp
        exact hx.line_win hrun.rtIn ((hx.seg hrun.rtIn hg0 hle).2.2.2.2 _ hi) hp
      · exact hx.win_stack hp (hx.scratch_ret (hx.callee_stk hrsp' hsr h).1)
    · obtain ⟨e1, e2, -, -, -⟩ := hx.seg hrun.rtIn hg0 hle
      obtain ⟨e3, e4, -, -, e5⟩ := hx.seg hrun.rtIn hg0 (show o' + x.group ≤ 8 * len by omega)
      have hi' : i < 8 * x.group := hi
      rcases h with h | h
      · obtain ⟨e, hj⟩ := inRange_base h
        have hj' := (Commit.off l.1 (8 * o') + w64 i - Commit.off l.1 (8 * o)).isLt
        have := congrArg BitVec.toNat e
        rw [NativeRustcX64.Sym.toNat_add_ofNat (Commit.off l.1 (8 * o)) _ (by omega),
          NativeRustcX64.Sym.toNat_add_ofNat (Commit.off l.1 (8 * o')) i (by omega)] at this
        omega
      · exact hx.stack_rtMem (hx.scratch_ret (hx.callee_stk hrsp' hsr h).1) (hx.line_rt hrun.rtIn (e5 i hi')).1

end GCtx

end

end ProverX64V3Clmul.Ntt.Gathered
