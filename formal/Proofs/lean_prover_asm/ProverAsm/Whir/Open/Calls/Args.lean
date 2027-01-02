module

public import ProverAsm.Whir.Open.Entry
public import ProverAsm.Whir.Open.Walk
import ProverAsm.Whir.Open.Free
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# The opening's arguments at a cut (x86-64)

The regions of the call's arguments but the `ProverState` (`a.regions.tail`: the stack's `Vec`, the claims, their points, …) are never written.

- `arg_keep`: their bytes are the entry's. `arg_seen`: such a region for a template. `arg_got`, `arg_own`: it is apart from a GOT slot and from a held block.
- `walk_al`: `tmpl_walk` for a template with aliases and with words of any size.
-/

namespace ProverAsm.Whir.Open

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m : MachineData} {q : BitVec 64}
  {f : Nat} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {r : BitVec 64 × Nat}

local notation "taken" => a.owned ++ a.psBufs.blocks

/-- **A byte of an argument's region** at the entry: off the stack, the runtime, the scratches, the pool, `IN_TASK`, the GOT slots, and the blocks and the `ProverState` that the call may write. -/
theorem arg_byte (hE : OpenPre rt S σ T pool wp tb cell sc a m0) (hr : r ∈ a.regions.tail) (hq : InRange r.1 r.2 q) :
    ¬ scratchRet m0 S q ∧ ¬ σ.own q ∧ ¬ InRegions (sc.regions T) q ∧ ¬ (DispatchReads pool wp T cell m0.dmem q ∨ WorkerMem σ wp T sc.tbs m0.dmem q) ∧ q ≠ inTaskAt tb ∧ GotApart q 1 ∧
      ¬ InRegions ((a.ps, proverStateBytes) :: taken) q := by
  obtain ⟨hrt, -, -, -, ⟨-, -, -, -, -, -, -, -, -, -, hsh⟩, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨hreg, -⟩, hscr, ⟨-, -, -, hshared, -, -⟩, -⟩ := hE
  have hr' : r ∈ a.regions ++ a.owned ++ a.psBufs.blocks := by
    rw [List.append_assoc]
    exact List.mem_append_left _ (List.mem_of_mem_tail hr)
  have hin : InRegions (a.regions ++ a.owned ++ a.psBufs.blocks) q := ⟨r, hr', hq⟩
  have h0 := hreg.1 r hr'
  refine ⟨Fragment.not_scratchRet_of_offStack hrt.1 h0.1 hq, fun h ↦ ?_, fun h ↦ hscr q h (inRegions_append.mpr (.inl hin)), fun h ↦ (hshared q h).2.2.2 (inRegions_append.mpr (.inr hin)), fun e ↦ ?_,
    fun l hl i hi hx ↦ ?_, fun ⟨b, hb, hq'⟩ ↦ ?_⟩
  · have := h0.2.1 _ hq
    rw [off, eq_add_off] at this
    exact this h
  · refine (hsh q (.inr (.inr (by rw [e]; simp [InRange])))).1 ?_
    exact inRegions_append.mpr (.inr (inRegions_append.mpr (.inl hin)))
  · refine h0.2.2 l hl i hi ?_
    have : gotAddr l + BitVec.ofNat 64 i = q := by
      have h1 : (gotAddr l + BitVec.ofNat 64 i - q).toNat = 0 := Nat.lt_one_iff.mp hx
      exact sub_eq_zero.mp (BitVec.eq_of_toNat_eq h1)
    rw [this]
    exact hq
  · have hw := (hreg.1 b (region_of hb)).1.1
    have hl := hreg.2
    rw [List.append_assoc] at hl
    rcases List.mem_cons.mp hb with rfl | hb
    · have hl : ((a.ps, 288) :: (a.regions.tail ++ (a.owned ++ a.psBufs.blocks))).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := hl
      exact not_both_of_apart ((List.pairwise_cons.mp hl).1 r (List.mem_append_left _ hr)) hw h0.1.1 hq' hq
    · exact not_both_of_apart ((List.pairwise_append.mp hl).2.2 r (List.mem_of_mem_tail hr) b hb) h0.1.1 hw hq hq'

/-- **The arguments stay**: a mapped byte of an argument's region, but for the `ProverState`'s. -/
theorem arg_keep (hE : OpenPre rt S σ T pool wp tb cell sc a m0) (hk : CallKept rt S σ T pool wp tb cell sc f taken a.ps m0 σ' lines own m) (hr : r ∈ a.regions.tail)
    (hm : (m0.dmem.get? q).isSome) (hq : InRange r.1 r.2 q) : m.dmem.get? q = m0.dmem.get? q := by
  obtain ⟨h1, h2, h3, h4, h5, -, h7⟩ := arg_byte hE hr hq
  exact hk.quiet hm h2 h1 h3 (fun h ↦ h4 (.inl (.inl h))) (fun hT h ↦ h4 (.inr (h.elim (fun h ↦ .inr ⟨hT, h⟩) fun ⟨i, _, hi, h⟩ ↦ .inl ⟨i, hi, .inr h⟩))) h5 h7

theorem arg_noWrap (hE : OpenPre rt S σ T pool wp tb cell sc a m0) (hr : r ∈ a.regions.tail) : NoWrap r.1 r.2 := by
  have hreg := hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  exact (hreg.1 r (List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_tail hr)))).1.1

/-- **A region of the arguments at a cut**, for a template. -/
theorem arg_seen (hE : OpenPre rt S σ T pool wp tb cell sc a m0) (hI : OpenImage S σ T pool wp tb cell sc a m0) (hk : CallKept rt S σ T pool wp tb cell sc f taken a.ps m0 σ' lines own m)
    (hr : r ∈ a.regions.tail) (hp : 0 < r.2) (hm : Mapped m0.dmem r.1 r.2) : Seen S m0 16 m.dmem r :=
  ⟨hp, arg_noWrap hE hr, fun i hi ↦ by rw [arg_keep hE hk hr (hm i hi) (inRange_lt' hi)]; exact hm i hi, fun _ hq ↦ (arg_byte hE hr hq).1, fun i hi hq ↦
    (hI.arg.2 _ (inRange_lt' hi)).2.2.1 ⟨r, List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_tail hr))), hq⟩⟩

/-- It is apart from a GOT slot. -/
theorem arg_got (hE : OpenPre rt S σ T pool wp tb cell sc a m0) (hk : CallKept rt S σ T pool wp tb cell sc f taken a.ps m0 σ' lines own m) (hr : r ∈ a.regions.tail) (hp : 0 < r.2) {l : Label}
    (hl : l ∈ runtimeSyms) : Apart (gotAddr l) 8 r.1 r.2 := by
  refine Fragment.apart_of_disjoint (by decide) hp ((got_at hk).1 l hl).2.1 (arg_noWrap hE hr) fun q hq hq' ↦ ?_
  refine (arg_byte hE hr hq').2.2.2.2.2.1 l hl _ hq ?_
  rw [eq_add_off]
  exact inRange_self (by decide)

/-- **No byte of it is in a held block.** -/
theorem arg_own (hE : OpenPre rt S σ T pool wp tb cell sc a m0) (hk : CallKept rt S σ T pool wp tb cell sc f taken a.ps m0 σ' lines own m) (hr : r ∈ a.regions.tail) (hm : (m0.dmem.get? q).isSome)
    (hq : InRange r.1 r.2 q) {b : BitVec 64 × Nat} (hb : b ∈ own) : ¬ InRange b.1 b.2 q := fun hx ↦ by
  obtain ⟨-, h2, h3, -, -, -, h7⟩ := arg_byte hE hr hq
  rcases hk.own_src hb hx with (hy | hy | ⟨i, hi, hy⟩) | ⟨r', hr', hy⟩
  · exact h2 hy
  · exact not_none_of_some hm hy
  · exact h3 (line_region hi hy)
  · exact h7 ⟨r', List.mem_cons_of_mem _ hr', hy⟩

end

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {F n : Nat} {k : Nat} {A : Cut2} {g : Nat → BitVec 64} {s0 st : MachineState} {rs : List (BitVec 64 × Nat)}

/-- **A walk** from a template with the frame and the regions `rs`, with vector registers and bounds. -/
theorem walk_all (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 n) (hS : F + 8 ≤ S)
    (hfm : Mapped st.data.dmem (frameReg m0 F n).1 (frameReg m0 F n).2) {code : List Directive} (hpl : Placed code k) {jt : List (Nat × Nat)} {cuts : List Nat}
    {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv) (hv : ∀ p ∈ A.vregs, VecOk (A.envAt k g st.data) p.2 (st.data.zmms.get512 p.1)) (hbd : ∀ p ∈ A.bounds, (p.1.eval (A.envAt k g st.data)).toNat < p.2) (hrs : A.regions g = frameReg m0 F n :: rs) (hr : ∀ r ∈ rs, Seen S m0 n st.data.dmem r)
    (hp : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hpc : st.pc = Host.addrOf (k + A.i)) (hregs : ∀ p ∈ A.regs, reg st.data p.1 = p.2.eval (A.envAt k g st.data))
    (hwords : ∀ w ∈ A.words, WordAt st.data.dmem ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (A.envAt k g st.data)).toNat)
    (hlab : ∀ p ∈ A.labels, (A.envAt k g st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec)
    (hal : ∀ p ∈ A.aliases, p.1.eval (A.envAt k g st.data) = (A.envAt k g st.data).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) (hs : Reaches s0 st)
    {R : MachineState → Prop} (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Reaches s0 st' → Eventually (step1 Host.exe) R st') lv) : Eventually (step1 Host.exe) R st := by
  refine walk_step hpl hw hpc (tmpl_wf H hAr hS hfm hrs hr hp) (Cut2.match_of hregs (fun w hw i hi ↦ ?_) hlab hal hv hbd) hret hs cont
  · have h := (hwords w hw).byte hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
    refine h.trans ?_
    unfold Sym.byteOf
    rw [Nat.pow_mul]
    rfl

/-- `walk_all` for a template with neither. -/
theorem walk_al (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 n) (hS : F + 8 ≤ S)
    (hfm : Mapped st.data.dmem (frameReg m0 F n).1 (frameReg m0 F n).2) {code : List Directive} (hpl : Placed code k) {jt : List (Nat × Nat)} {cuts : List Nat}
    {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv) (hv : A.vregs = []) (hbd : A.bounds = []) (hrs : A.regions g = frameReg m0 F n :: rs) (hr : ∀ r ∈ rs, Seen S m0 n st.data.dmem r)
    (hp : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hpc : st.pc = Host.addrOf (k + A.i)) (hregs : ∀ p ∈ A.regs, reg st.data p.1 = p.2.eval (A.envAt k g st.data))
    (hwords : ∀ w ∈ A.words, WordAt st.data.dmem ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (A.envAt k g st.data)).toNat)
    (hlab : ∀ p ∈ A.labels, (A.envAt k g st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec)
    (hal : ∀ p ∈ A.aliases, p.1.eval (A.envAt k g st.data) = (A.envAt k g st.data).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) (hs : Reaches s0 st)
    {R : MachineState → Prop} (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Reaches s0 st' → Eventually (step1 Host.exe) R st') lv) : Eventually (step1 Host.exe) R st :=
  walk_all H hAr hS hfm hpl hw (fun _ hp ↦ by rw [hv] at hp; cases hp) (fun _ hp ↦ by rw [hbd] at hp; cases hp) hrs hr hp hpc hregs hwords hlab hal hret hs cont

end

#guard_axioms arg_keep
#guard_axioms walk_al

end

end ProverAsm.Whir.Open
