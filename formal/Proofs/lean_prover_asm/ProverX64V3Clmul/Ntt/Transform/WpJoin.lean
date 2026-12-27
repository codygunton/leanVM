module

public import ProverX64V3Clmul.Ntt.Transform.WpAfter
public meta import ProverX64V3Clmul.Ntt.Transform.PoJoin
public meta import ProverX64V3Clmul.Ntt.Transform.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Transform
import ProverAsm.Heavy

/-!
# `transform`: after a pass's dispatch, to the loop's end (452)

- `win_join`: 678 to 452, the release of the pool's locks. The pool is in R14, and the dispatch lock's address is
  computed from it.
- `c452`: the loop's end, the pass's first layer at `96(%rsp)` (ghost `80`) and its layers in R12 (ghost `83`).
- `Call.at452_of`: the machine is at `c452` after either path of the dispatch.
- `Call.WGathered.at452`: from the end of the wait to `c452`, with the record between two passes.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.Transpose (cut_byte env_byte ghostVal)

set_option Elab.async false

@[expose] public section

/-- The walk's cuts: the loop's end and the slow paths. -/
def wjCuts : List Nat := [452, 716, 776, 783, 790, 800, 810, 1520, 1897]

sym_walk wJoinW := run AdditiveNttF64Transform.code jt wjCuts 678 (joinS .r14 (.ptr 3 536))

/-- **After a pass** (`.L…_79`, directive `452`): R12 the pass's layers, the pass's first layer at `96(%rsp)`. -/
def c452 : Cut2 := gBase (.lit 0) 452 [(.r12, .var 83)] [⟨0, 104, 8, .var 80⟩]

/-- **The cuts of the two paths before the pass runs**: `c619` and `c728`. -/
def pCut (i r : Nat) (regs : List (Reg64 × Sym)) : Cut2 :=
  { gBase (.lit 0) i regs (passW ++ [⟨7, 0, 1, .lit 1⟩]) with ret := r }

/-- The registers of `c728` but RSP. -/
def regs728 : List (Reg64 × Sym) := [(.rdi, .ptr 0 216), (.rsi, .lit 0), (.rdx, .var 87)] ++ regsN

theorem c619_cut : c619 = pCut 619 c619.ret regsN := rfl

theorem c728_cut : c728 = pCut 728 729 regs728 := rfl

end

public section

/-- The words that `c452` knows are words of these cuts: ghosts, in the regions, and off the words of the frame that the
two paths write. -/
theorem c452_words : (c452.words.all fun w => (pCut 0 0 []).words.contains w &&
    decide (w.r ≠ 0 ∨ 20 ≤ w.off ∨ 8 ≤ w.off ∧ w.off + w.n ≤ 16) &&
    decide (w.off + w.n ≤ sizeAt (pCut 0 0 []).toCut w.r) && ghostVal w.v) = true := by
  decide +kernel

theorem c452_labels : c452.labels = [(topologyLabel, 5)] := by
  decide +kernel

/-- A byte of the frame that no path writes. -/
theorem win_word_off {B : BitVec 64} (hB : B.toNat + 632 ≤ 2 ^ 64) {o : Nat} (h : (20 ≤ o ∨ 8 ≤ o ∧ o < 16) ∧ o < 632) :
    ¬ passSite.InWr B (B + BitVec.ofNat 64 o) := by
  rintro ⟨w, hw, hq⟩
  have hw : w ∈ [((16 : Nat), (4 : Nat)), (0, 8)] := hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · have hq : InRange (B + BitVec.ofNat 64 16) 4 (B + BitVec.ofNat 64 o) := hq
    rw [po_in (by decide) (by omega), po_add (by omega)] at hq
    omega
  · have hq : InRange (B + BitVec.ofNat 64 0) 8 (B + BitVec.ofNat 64 o) := hq
    rw [po_in (by decide) (by omega), po_add (by omega)] at hq
    omega

section
variable [Host] {k : Nat} {c : Call} {S s t : Nat} {it : BitVec 64} {R : BitVec 64 → Prop}

/-- **The release of the pool's locks after a pass**, `B` the frame's base. -/
theorem win_join (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) {st : MachineState} {B p : BitVec 64}
    (hwf : (poEnv B p st.data).WFRo) (hpc : st.pc = Host.addrOf (k + 678)) (hsp : rspOf st.data = B + 8#64)
    (hpR : reg st.data .r14 = p) (h : WaitEnd p st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + 452) ∧ rspOf st'.data = B + 8#64 ∧
      st'.data.df = st.data.df ∧ reg st'.data .r12 = reg st.data .r12 ∧ Released p st.data.dmem st'.data.dmem) st :=
  (join_run (rv := [(.r12, .reg .r12)]) (stop := 452) hk wJoinW (by decide +kernel) hwf hpc hsp hpR rfl h).mono
    fun _ ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4 _ List.mem_cons_self, h5⟩

/-- **The machine at 452 is at `c452`**, `s0` the state at the path's cut (619 or 728): the cut's registers, no byte of
the regions released, and none written but the site's words of the frame. -/
theorem Call.at452_of (hp : Pre c) {i r : Nat} {regs : List (Reg64 × Sym)}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s0 st : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) (pCut i r regs) P g s0 (rtRel R)) (hR : ∀ q, R q → c.RtGone q)
    (hT : c.WAt it s t g s0.data) (h83 : (g 83).toNat = c.gAt s)
    (hpc : st.pc = Host.addrOf (k + 452)) (hsp : rspOf st.data = c.fbase + 8#64) (h12 : reg st.data .r12 = g 83)
    (hdf : st.data.df = false) (hkept : KeptOff c.RtGone s0.data.dmem st.data.dmem)
    (gone : ∀ q, InRegions c.regs q ∨ q = it → ¬ c.RtGone q)
    (same : ∀ q, InRegions c.regs q ∨ q = it → ¬ passSite.InWr c.fbase q →
      st.data.dmem.get? q = s0.data.dmem.get? q) :
    At2 k c.m0 fsz c.Out (fun _ _ => False) c452 (fun g d => c.WAt it s t g d ∧ (g 83).toNat = c.gAt s) g st
      (rtRel c.RtGone) := by
  have h17 : g 17 = c.fbase := (fixed_vals hA).1
  -- a byte of one of the cut's regions
  have byte : ∀ (r' : Nat) (b : BitVec 64) (n : Nat), ((pCut i r regs).regions g)[r']? = some (b, n) → ∀ j < n,
      InRegions c.regs (b + BitVec.ofNat 64 j) ∨ b + BitVec.ofNat 64 j = it := fun r' b n hb j hj => by
    by_cases hr : r' ∈ (pCut i r regs).born
    · have hr : r' ∈ [7] := hr
      obtain rfl := List.mem_singleton.mp hr
      have h7 : ((pCut i r regs).regions g)[7]? = some (g 81, 1) := rfl
      have hb1 : (g 81, 1) = (b, n) := Option.some.inj (h7.symm.trans hb)
      cases hb1
      obtain rfl : j = 0 := by omega
      exact .inr ((BitVec.add_zero _).trans hT.addr)
    · exact .inl (Classical.not_not.mp (hA.outer r' b n hb hr j hj))
  have h0 : ((pCut i r regs).regions g)[0]? = some (g 17, fsz + 8) := rfl
  have hB : c.fbase.toNat + 632 ≤ 2 ^ 64 := hp.fr_nw
  have hwf : (c452.envAt k g st.data).WFRo := by
    refine ⟨hA.wf.noWrap, fun r' b n hb j hj => ?_, hA.wf.disjointOf⟩
    exact hkept _ (gone _ (byte r' b n hb j hj)) (hA.wf.mapped r' b n hb j hj)
  refine ⟨hpc, hA.fixed, hwf, ?_, ?_, fun a hn => ?_, hA.outer, hA.born,
    hT.congr (fun _ _ => rfl) (hdf.trans hT.df.symm), h83⟩
  · -- the registers, the words and the aliases
    refine Cut2.match_of (fun p hr => ?_) (fun w hw j hj => ?_) (fun p hl => ?_)
      (ga_alias (B := c452) rfl rfl hT.stk) (fun p hv => absurd hv List.not_mem_nil)
      fun p hb => absurd hb List.not_mem_nil
    · have hr : p ∈ [(Reg64.rsp, Sym.ptr 0 8), (.r12, .var 83)] := hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · have b0 : (c452.envAt k g st.data).base 0 = g 17 :=
          Env.base_eq (regions_at (A := c452) (r := 0) (j := 17) (n := fsz + 8) rfl)
        show rspOf st.data = (c452.envAt k g st.data).base 0 + BitVec.ofInt 64 8
        rw [b0, h17]
        exact hsp
      · exact h12
    · have hx := List.all_eq_true.mp c452_words w hw
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hx
      obtain ⟨⟨⟨hmem, hoff⟩, hsz⟩, hgv⟩ := hx
      have hsz : w.off + w.n ≤ sizeAt (pCut i r regs).toCut w.r := hsz
      obtain ⟨b, N, hb, hlt⟩ := cut_byte (C := (pCut i r regs).toCut) (g := g) hsz hj
      have old := hA.m.known w hmem j hj
      rw [env_byte (C := pCut i r regs) (d := s0.data) hb] at old
      have h8 : ¬ passSite.InWr c.fbase (b + BitVec.ofNat 64 (w.off + j)) := fun hx => by
        by_cases hr : w.r = 0
        · rw [hr] at hb
          have hb1 : (g 17, fsz + 8) = (b, N) := Option.some.inj (h0.symm.trans hb)
          cases hb1
          have hf : fsz + 8 = 632 := rfl
          rw [h17] at hx
          exact win_word_off hB (by omega) hx
        · have hnw0 : NoWrap (g 17) (fsz + 8) := hA.wf.noWrap 0 _ _ h0
          have hap : Apart (g 17) (fsz + 8) b N :=
            hA.wf.disjointOf 0 w.r (g 17) b (fsz + 8) N (show (0 : Nat) ∉ [1, 2, 5, 6] by decide) (Ne.symm hr) h0 hb
          refine Fragment.not_apart hnw0 (hA.wf.noWrap w.r b N hb) ?_ (ProverAsm.Runtime.inRange_ofLt hlt) hap
          rw [h17]
          exact passSite_ok.inWr hx
      refine (congrArg (fun a => st.data.dmem.get? a) (env_byte (C := c452) (d := st.data) hb)).trans
        ((same _ (byte w.r b N hb _ hlt) h8).trans (old.trans ?_))
      exact congrArg (fun v => some (NativeRustcX64.Sym.byteOf v j))
        (ghostVal_same (E := (pCut i r regs).envAt k g s0.data) (E' := c452.envAt k g st.data) rfl rfl hgv)
    · rw [c452_labels] at hl
      obtain rfl := List.mem_singleton.mp hl
      exact hA.m.labels topologyLabel 5 rfl
  · -- the data memory of the entry
    have hk : KeptRel (rtRel c.RtGone) c.m0.dmem s0.data.dmem := hA.kept.mono_rt hR
    exact KeptOff.rel fun p hg hm => hkept p hg (hk.getRt hg hm)
  · -- memory off the frame, the source's tag and the byte
    have hreg : InRegions c.regs a := Classical.not_not.mp fun ho => hn (.inr (.inr (.inl ho)))
    refine (same a (.inl hreg) fun h8 => hn (.inl ?_)).trans (hA.frame a fun hx => hn hx)
    have hlt : c.fbase.toNat ≤ a.toNat ∧ a.toNat < c.fbase.toNat + 624 := by
      obtain ⟨w, hw, hq⟩ := h8
      have hw : w ∈ [((16 : Nat), (4 : Nat)), (0, 8)] := hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · have hq : InRange (c.fbase + BitVec.ofNat 64 16) 4 a := hq
        rw [po_in (by decide) (by omega)] at hq
        omega
      · have hq : InRange (c.fbase + BitVec.ofNat 64 0) 8 a := hq
        rw [po_in (by decide) (by omega)] at hq
        omega
    refine ⟨(0, 0, 624), List.mem_cons_self, g 17, fsz + 8, h0, ?_, ?_⟩
    · rw [h17]
      exact hlt.1
    · rw [h17]
      exact hlt.2

variable {inP : Bool} {ev tb : BitVec 64} {σ : RtState} {stream : Bool} {ls : Nat → BitVec 64 × Nat} {m : MachineData}

/-- **From the end of the pool's wait to `c452`**, `s0` the state at 619. -/
theorem Call.WGathered.at452 {s0 st : MachineState} (h : c.WGathered it k S s inP ev tb stream σ ls s0.data.dmem m st)
    (hS0 : PoolSite (winSite s) c it ls σ s0.data) (L : c.LateP it σ ls s0.data.dmem)
    (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hp : Pre c) (hl : c.LayerOk s) (hit : c.ItOk it)
    (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q) (hs : c.PubShared it)
    (hin : c.InlShared it) (hc : c.CallerOff it) (hcp : c.CallerPool it) (hS : S + drainFrame + 624 ≤ c.S)
    (hR : ∀ q, R q → c.RtGone q) {g : Nat → BitVec 64}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c619 (c.WPool it s inP) g s0 (rtRel R)) :
    Eventually (step1 Host.exe) (fun st' => At2 k c.m0 fsz c.Out (fun _ _ => False) c452
        (fun g d => c.WAt it s (winSrc inP).tag g d ∧ (g 83).toNat = c.gAt s) g st' (rtRel c.RtGone) ∧
      (∃ σ' ls', c.LateP it σ' ls' st'.data.dmem) ∧ Released c.pool st.data.dmem st'.data.dmem) st := by
  obtain ⟨_, E⟩ := id h.entry
  obtain ⟨σ', lines', P⟩ := id h.post
  have hN := hA.p.1
  have hX := winSite_ok s
  -- the registers at the end of the wait
  have hout : k + (winSite s).ret + (winSite s).out = k + 678 := Nat.add_assoc k 660 18
  obtain ⟨hsp, haft, hdf⟩ := hX.at_out hk h.regs (by rw [hout]; exact h.pc)
  have haft : ∀ r ∈ [Reg64.r14, .r12], reg st.data r = reg m r := haft
  have hsp : rspOf st.data = c.fbase + 8#64 := by rw [hsp, E.rsp]
  have h14 : reg st.data .r14 = c.pool := (haft _ List.mem_cons_self).trans E.pool
  have h12 : reg st.data .r12 = g 83 := by
    refine (haft _ (List.mem_cons_of_mem _ List.mem_cons_self)).trans (BitVec.eq_of_toNat_eq ?_)
    exact E.regs.2.trans hN.layers.symm
  -- nothing of the entry's memory is gone but what the claims may release
  have hgone : KeptOff c.RtGone s0.data.dmem st.data.dmem := fun q hn hm =>
    P.saved.2 q (fun hx => hn (L.gone E hx)) (E.mem.kept q hm)
  have own : ∀ q, InRegions c.regs q ∨ q = it → ¬ c.σ.own q := by
    rintro q (hq | rfl)
    · exact (hp.regs_off harg hS hq).1
    · exact hit.2.1
  have hW := h.same hp hl
  refine (win_join hk (E.env_wf hS0 hp hs P.saved.2) h.pc hsp h14
    (hW.waitEnd E hS0 hX hp hs hS fun _ hq hx => (hp.window_off hin hx).1 hq)).mono
    fun st' ⟨p1, p2, p3, p4, hrel⟩ => ⟨?_, h.late hS0 L hp hl hin hs hS hrel, hrel⟩
  have hA' : At2 k c.m0 fsz c.Out (fun _ _ => False) (pCut 619 c619.ret regsN) (c.WPool it s inP) g s0 (rtRel R) := by
    rw [← c619_cut]
    exact hA
  refine Call.at452_of hp hA' hR hN.toWAt hN.layers p1 p2 (p4.trans h12) (p3.trans hdf)
    (fun q hn hm => hrel.kept q (hgone q hn hm)) (fun q hq => hp.regs_gone hit hin hs hc (own q hq) hq)
    fun q hq hw => ?_
  obtain ⟨e1, e2⟩ := hW.regs_same E hS0 hX hp hit harg hs hin hc hcp hS hq hw
  rw [hrel.far q e2, e1]

end

end

#guard_axioms win_join
#guard_axioms Call.at452_of
#guard_axioms Call.WGathered.at452

end ProverX64V3Clmul.Ntt.Transform
