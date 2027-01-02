module

public import ProverAsm.Whir.Rec.OpenFirst.PathPush
public import ProverAsm.Whir.Rec.OpenFirst.PathGrow
import ProverAsm.Whir.Rec.OpenFirst.PathSites
import all ProverAsm.Whir.Rec.OpenFirst.PathWalks
import all ProverAsm.Whir.Rec.OpenFirst.PathDrop
import ProverAsm.Whir.Rec.OpenFirst.Fill
import ProverAsm.Whir.Rec.OpenFirst.FillRow
import ProverAsm.Whir.Rec.OpenFirst.RowCopy
import ProverAsm.Whir.Rec.OpenLater.Back
import ProverX64V3Clmul.Whir.Open.HeapWalk.Block
import ProverAsm.Heavy

/-!
# The openings of level 0: a node's digest becomes a token (x86-64)

`path_put`: from directive 4120, where the node is found, to 4049: a block of 32 bytes is allocated, the digest copied to it, and the block goes to the list, which grows where it is full. Or an allocation was refused.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Whir.Rec.Kit ProverX64V3Clmul.Whir.Open ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Whir.Rec.Rounds (gh off_stack)
open ProverX64V3Clmul.Whir.Open.GrowVecs (GrowVecsSpec)
open ProverX64V3Clmul.KeccakGkr.RowsSums

set_option linter.unusedSectionVars false

public section

/-- **Bytes copied word by word.** -/
theorem copy_words {d d' : DataMem} {p p' : BitVec 64} {xs : List UInt8} {n : Nat} (hl : xs.length = 8 * n) (h : BytesAt d p xs) (hm : Mapped d p (8 * n))
    (hw : ∀ i < n, ProverAsm.Runtime.WordAt d' (p' + BitVec.ofNat 64 (8 * i)) 8 (wordOf d (p + BitVec.ofNat 64 (8 * i)) 8)) : BytesAt d' p' xs := fun i hi ↦ by
  have hi' : i < 8 * n := hl ▸ hi
  have e : ∀ q : BitVec 64, q + BitVec.ofNat 64 i = q + BitVec.ofNat 64 (8 * (i / 8)) + BitVec.ofNat 64 (i % 8) := fun q ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod]
  have h8 : i % 8 < 8 := Nat.mod_lt _ (by decide)
  have hmw : Mapped d (p + BitVec.ofNat 64 (8 * (i / 8))) 8 := fun j hj ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hm _ (by omega)
  have h1 : ProverAsm.Runtime.WordAt d (p + BitVec.ofNat 64 (8 * (i / 8))) 8 _ := ⟨hmw, rfl⟩
  rw [← h i hi, e p', e p, (hw (i / 8) (by omega)).byte h8, h1.byte h8]

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 mS : MachineData} {lines : Nat → BitVec 64 × Nat} {own1 : List (BitVec 64 × Nat)} {P : PathN} {tp b bp rr e : BitVec 64} {tc K y bc : Nat} {ts : List (BitVec 64 × List UInt8)} {ks : List Nat} {xs : List UInt8}
  {k : Nat} {s0 st : MachineState} {Z : MachineState → Prop}
variable (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hp : Placed recCode k) (hSr0 : Sr + (recFrame + 16) ≤ S)
include H hAr hp hSr0

local notation "Path'" => PathAt rt S σ T pool wp tb cell sc blocks ps m0 lines own1 P mS
local notation "Go" => Eventually (step1 Host.exe)

/-- The end of the step: the state at 4049 with one more token. -/
abbrev PutEnd (Q : RtState → BitVec 64 → Nat → List (BitVec 64 × List UInt8) → MachineData → Prop) (k : Nat) (m0 : MachineData) (d : DataMem) (sp rr e : BitVec 64) (K c : Nat)
    (ts : List (BitVec 64 × List UInt8)) (xs : List UInt8) (s0 : MachineState) (G : MachineState → Prop) : Prop :=
  ∀ st' σ2 tp' tc' b, st'.pc = Host.addrOf (k + 4049) → Q σ2 tp' tc' (ts ++ [(b, xs)]) st'.data → FrSame m0 recFrame (recFrame + 8 + 8) [(0, 8), (1168, 1192)] d st'.data.dmem → reg st'.data .rbp = sp → reg st'.data .r15 = rr →
    reg st'.data .r8 = BitVec.ofNat 64 K → reg st'.data .r9 = e → reg st'.data .r10 = BitVec.ofNat 64 c → reg st'.data .rsi = fr m0 3136 → Reaches s0 st' → G st'

/-- The exit of a refused block of a digest, directive 9067. -/
theorem refused_digest {σ2 : RtState} {own : List (BitVec 64 × Nat)} (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ2 lines own st.data) (hpc : st.pc = Host.addrOf (k + 9067)) (hr : Reaches s0 st)
    (cont : ∀ st', RefusedExit st' → Reaches s0 st' → Go Z st') : Go Z st := by
  have hM := Mid.start (L := []) (R := []) hk
  have hA : Mid8At m0 [] p9067 (mg m0 st.data [] [] []) := rfl
  refine mid_walk8 H hAr hM (by omega) hp q9067 hA extra_nil .nil hpc (us := []) (os := []) rfl rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl trivial trivial trivial trivial ⟨rfl, trivial⟩ hr ⟨fun st' hl hr' ↦ ?_, trivial⟩
  refine cont st' (.inl ⟨hl.2.2.1, ?_⟩) hr'
  rw [leaf_reg hl (v := .lit 1) rfl]
  exact (show BitVec.ofNat 64 1 ≠ 0 by decide)

/-- **The digest is copied**, and the block goes to the list. -/
theorem path_copy (hg : GrowVecsSpec rt Sr) (h : Path' recFrame [(b, 32)] σ' tp tc ts ks st.data) (hc : 8 * ks.length ≤ P.cS) (h0 : 0 < ts.length) (ht : ts.length ≤ 2 ^ 30) (hs : (bp, bc) ∈ own1) (hy : 32 * (y + 1) ≤ bc)
    (hxl : xs.length = 32) (hx : BytesAt st.data.dmem (bp + BitVec.ofNat 64 (32 * y)) xs) (w96 : FrWord m0 96 K st.data) (w560 : FrWord m0 560 e.toNat st.data) (hpc : st.pc = Host.addrOf (k + 4126)) (hax : reg st.data .rax = b)
    (hbp : reg st.data .rbp = P.sp) (h15 : reg st.data .r15 = rr) (hbx : reg st.data .rbx = BitVec.ofNat 64 y) (h12 : reg st.data .r12 = bp) (hr : Reaches s0 st) (stop : ∀ st', StageStop (recStage k) s0 st' → Z st')
    (cont : PutEnd (fun σ2 tp' tc' ts' m ↦ Path' recFrame [] σ2 tp' tc' ts' ks m) k m0 st.data.dmem P.sp rr e K P.c ts xs s0 (Go Z)) : Go Z st := by
  have hfr : recFrame = 7816 := rfl
  have hS : recFrame + 8 ≤ S := by omega
  obtain ⟨m1, m2, m3, hnd⟩ := h.mem
  have hk := h.kept
  have mb : (b, 32) ∈ [(b, 32)] ++ (tokBs ts ++ (tp, 24 * tc) :: (P.sp, P.cS) :: own1) := by simp
  have ms := m3 _ hs
  have hbc : bp.toNat + bc < 2 ^ 64 := (hk.la.2.2 _ (hk.own.live _ ms)).2.2.2.2.2
  have hne : (bp, bc) ≠ (b, 32) := fun e ↦ by
    rw [List.singleton_append, List.nodup_cons] at hnd
    exact hnd.1 (e ▸ by simp [hs])
  have pb := part_ok hk ms (o := 32 * y) (n := 32) (by show _ ≤ bc; omega) (by decide)
  have pn := part_ok hk mb (o := 0) (n := 32) (by show 0 + 32 ≤ 32; decide) (by decide)
  have hb0 : b + BitVec.ofNat 64 0 = b := BitVec.add_zero b
  let es : List (BitVec 64 × Nat) := [(bp + BitVec.ofNat 64 (32 * y), 32), (b, 32)]
  have hE : Extra S m0 st.data es := by
    refine extra_of H hk (fun r hr ↦ ?_) (List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩)
    · simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨by show 0 < 32; decide, _, ms, 32 * y, rfl, by show 32 * y + 32 ≤ bc; omega⟩
      · exact ⟨by show 0 < 32; decide, _, mb, 0, hb0.symm, by show 0 + 32 ≤ 32; decide⟩
    · obtain rfl := List.mem_singleton.mp hr
      have := parts_apart hk ms mb hne (o := 32 * y) (n := 32) (o' := 0) (n' := 32) (by show _ ≤ bc; omega) (by show 0 + 32 ≤ 32; decide) (by decide) (by decide)
      rw [show (b, 32).1 + BitVec.ofNat 64 0 = b from hb0] at this
      exact this
  have hO : InOwn ([(b, 32)] ++ (tokBs ts ++ (tp, 24 * tc) :: (P.sp, P.cS) :: own1)) es := fun r hr ↦ by
    simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, ms, pb.2.2.2.2⟩
    · exact ⟨_, mb, fun _ h ↦ h⟩
  let rs : List (BitVec 64) := [P.sp, b, 0, rr, 0, BitVec.ofNat 64 y, bp]
  have hA : Mid8At m0 es p4126 (mg m0 st.data es rs []) := rfl
  let E := p4126.envAt k (mg m0 st.data es rs []) st.data
  have b1 : E.base 1 = bp + BitVec.ofNat 64 (32 * y) := base8' (i := 0) hA rfl
  have b2 : E.base 2 = b := base8' (i := 1) hA rfl
  have gv : ∀ {o x : Nat}, FrWord m0 o x st.data → (NativeRustcX64.Sym.var (1000 + o)).eval E = BitVec.ofNat 64 x := fun {o x} h ↦ gfv.trans (by rw [show fv m0 st.data o = x from h.2])
  have htc : tp.toNat + 24 * tc < 2 ^ 64 := (hk.la.2.2 _ (hk.own.live _ m1)).2.2.2.2.2
  have q := nv_eq (gv h.len) (gv h.cap) (by omega) (by omega)
  have al1 : (NativeRustcX64.Sym.bin .add .W64 (.var 24) (.bin .shl .W64 (.var 23) (.lit 5))).eval E = E.base 1 + BitVec.ofInt 64 0 := by
    refine (pv_add (a := .var 24) (E := E) (i := 0) (p0 bp) (nv_shl (a := .var 23) (E := E) (x := y) rfl (n := 5) (by decide)) (n := 32 * y) (by omega)).trans ?_
    rw [b1]
    exact at0 _
  have al2 : (NativeRustcX64.Sym.var 19).eval E = E.base 2 + BitVec.ofInt 64 0 := by
    rw [b2]
    exact at0 _
  have v0 : ∀ i < 4, hasWord p4126 q4126.S0 2 (8 * i) (.load 1 (8 * i) 8) = true := by decide +kernel
  have v1 : ∀ i < 4, hasWord p4126 q4126.S1 2 (8 * i) (.load 1 (8 * i) 8) = true := by decide +kernel
  -- The digest is in the block.
  have copied : ∀ {lf : Leaf} {st' : MachineState}, lf.Holds E k st' → (∀ i < 4, hasWord p4126 lf.S 2 (8 * i) (.load 1 (8 * i) 8) = true) → BytesAt st'.data.dmem b xs := fun {lf st'} hl hv ↦ by
    refine copy_words (n := 4) hxl hx pb.1 fun i hi ↦ ?_
    have h1 := word8 hA hl (i := 1) (o := 8 * i) (hv i hi) rfl
    have h3 := load_reg (A := p4126) (g := mg m0 st.data es rs []) (d := st.data) (ret := (Host.addrOf (k + p4126.ret)).toBitVec) (r := 1) (o := 8 * i) (sz := 32) (b := bp + BitVec.ofNat 64 (32 * y)) (by rw [show p4126.regions _ = _ from hA]; rfl)
    have h3 : (NativeRustcX64.Sym.load 1 (8 * i) 8).eval E = _ := h3
    have h1 : ProverAsm.Runtime.WordAt st'.data.dmem (b + BitVec.ofNat 64 (8 * i)) 8 ((NativeRustcX64.Sym.load 1 (8 * i) 8).eval E).toNat := h1
    rw [h3, toNat_of (word_lt _ _)] at h1
    exact h1
  have hnb : ∀ x ∈ tokBs ts ++ (tp, 24 * tc) :: (P.sp, P.cS) :: own1, x ≠ (b, 32) := fun x hx e ↦ by
    rw [List.singleton_append, List.nodup_cons] at hnd
    exact hnd.1 (e ▸ hx)
  have hlim : ∀ {lf : Leaf} {st' : MachineState} {f' o : Nat} {lim : List (Nat × Nat × Nat)}, lf.Holds E k st' → lf.S.reg .rsp = some (.ptr 0 (o : Int)) → o + f' = recFrame + 8 → writesWithin lf.S lim = true → lf.S.reg .r14 = some (.reg .r14) →
      within (frOf lim) [(0, 8)] = true → (∀ p ∈ lim, (p.1 = 0 ∧ p.2.2 + 40 ≤ recFrame) ∨ p = (2, 0, 32)) → Path' f' [(b, 32)] σ' tp tc ts ks st'.data ∧ FrSame m0 recFrame (recFrame + 8 + 8) [(0, 8)] st.data.dmem st'.data.dmem :=
    fun {lf st' f' o lim} hl hsp ho hw h14 hL hp ↦ by
    obtain ⟨hm, -⟩ := mid_leaf8 (f' := f') (o := o) (lim := lim) H hAr (Mid.start (L := [(0, 8)]) (R := (ps, proverStateBytes) :: (tokBs ts ++ (tp, 24 * tc) :: (P.sp, P.cS) :: own1)) hk) hS hA hE hO
      (fun x hx ↦ (List.mem_cons.mp hx).imp_right fun h ↦ List.mem_append_right _ h) hl hsp ho hw hL (allOf_of_forall fun p hpm ↦ (hp p hpm).imp_right fun e ↦ by
        subst e
        exact ⟨1, _, rfl, rfl, Nat.le_refl _, _, mb, fun hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ hk.own_ps H mb (q := b) (inRange_self (by show 0 < 32; decide)) (by rw [Prod.mk.injEq] at e; rw [e.1]; exact inRange_self (by decide)))
          fun h ↦ hnb _ h rfl, fun _ h ↦ h⟩) h14
    exact ⟨h.still hm.kept hm.frame hm.same (by decide) hc hm.r14, hm.frame⟩
  refine mid_walk8 H hAr (Mid.start (L := []) (R := []) hk) hS hp q4126 hA hE hO hpc (us := [1184, 1168]) (os := []) rfl rfl (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨hax, hbp, h15, hbx, h12, trivial⟩ trivial ⟨al1, al2, trivial⟩ trivial
    ⟨trivial, rfl, trivial⟩ hr ⟨fun st1 hl hr1 ↦ ?_, fun st1 hl hr1 ↦ ?_, trivial⟩
  · have hc1 := isN q hl.2.1.1
    obtain ⟨h1, hf1⟩ := hlim (f' := recFrame) (o := 8) (lim := [(2, 0, 32)]) hl rfl (by omega) rfl rfl rfl (by simp)
    have hle := h.le
    refine path_push H hAr hS hp h1 hc (by omega) hxl (copied hl v0) (hf1.frWord w96 (by decide) (by decide)) (hf1.frWord w560 (by decide) (by decide)) hl.2.2 (leaf_reg hl (v := .var 18) rfl) (leaf_reg hl (v := .var 21) rfl)
      ((leaf_reg hl rfl).trans (gv h.len)) (leaf_reg hl (v := .var 19) rfl) hr1 fun st2 hpc2 h2 hf2 a1 a2 a3 a4 a5 a6 hr2 ↦ ?_
    exact cont st2 σ' tp tc b hpc2 h2 ((hf1.trans hf2).mono (by decide)) a1 a2 a3 a4 a5 a6 hr2
  · have hc1 := isNN q hl.2.1.1
    obtain ⟨h1, hf1⟩ := hlim (f' := recFrame + 8) (o := 0) (lim := [(0, 0, 8), (2, 0, 32)]) hl rfl (by omega) rfl rfl rfl (by simp; omega)
    refine path_grow hg H hAr (by omega) h1 hc (by omega) (by omega) hl.2.2.1 ((leaf_reg hl (v := .ptr 0 1176) rfl).trans (ptr8 hA 1168)) hr1 (fun st2 σ2 tp' tc' hpc2 h2 hlt2 hle2 hf2 hs2 hsv2 hr2 ↦ ?_)
      fun st' h1 h2 ↦ stop _ (rec_sub callee_grow hr1 hl.2.2.1 h1 h2)
    have hret : retOf st1.data = Host.addrOf (k + 4136) := hl.2.2.2
    have hpc2 : st2.pc = Host.addrOf (k + 4136) := hpc2.trans hret
    have hb2 : BytesAt st2.data.dmem b xs := fun i hi ↦ by
      have hi' : i < 32 := hxl ▸ hi
      rw [← copied hl v1 i hi]
      exact hs2 (b, 32) (List.mem_cons_of_mem _ (by simp)) _ (inRange_lt' hi')
    have rb : reg st2.data .rbx = BitVec.ofNat 64 ts.length := (hsv2 .rbx rfl).trans ((leaf_reg hl rfl).trans (gv h.len))
    have c1 : reg st1.data .rbp = P.sp := leaf_reg hl (v := .var 18) rfl
    have c2 : reg st1.data .r15 = rr := leaf_reg hl (v := .var 21) rfl
    have c3 : reg st1.data .r13 = b := leaf_reg hl (v := .var 19) rfl
    have r1 := (hsv2 .rbp rfl).trans c1
    have r2 := (hsv2 .r15 rfl).trans c2
    have r3 := (hsv2 .r13 rfl).trans c3
    let rs2 : List (BitVec 64) := [P.sp, b, 0, rr, 0, BitVec.ofNat 64 ts.length]
    have hA2 : Mid8At m0 [] p4136 (mg m0 st2.data [] rs2 []) := rfl
    refine mid_walk8 H hAr (Mid.start (L := []) (R := []) h2.kept) hS hp q4136 hA2 extra_nil .nil hpc2 (us := []) (os := []) rfl rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl
      ⟨r1, r2, rb, r3, trivial⟩ trivial trivial trivial ⟨trivial, trivial⟩ hr2
      ⟨fun st3 hl3 hr3 ↦ ?_, trivial⟩
    obtain ⟨h3, hf3, hs3⟩ := h2.leaf (f' := recFrame) (o := 8) (lim := []) H hAr hS hc hA2 extra_nil .nil hl3 rfl (by omega) rfl rfl rfl trivial
    have hb3 : BytesAt st3.data.dmem b xs := fun i hi ↦ by
      have hi' : i < 32 := hxl ▸ hi
      rw [← hb2 i hi]
      exact hs3 (b, 32) (List.mem_cons_of_mem _ (by simp)) _ (inRange_lt' hi')
    have f13 := (hf1.trans hf2).trans hf3
    refine path_push H hAr hS hp h3 hc (by omega) hxl hb3 (f13.frWord w96 (by decide) (by decide)) (f13.frWord w560 (by decide) (by decide)) hl3.2.2 (leaf_reg hl3 (v := .var 18) rfl) (leaf_reg hl3 (v := .var 21) rfl)
      (leaf_reg hl3 (v := .var 23) rfl) (leaf_reg hl3 (v := .var 19) rfl) hr3 fun st4 hpc4 h4 hf4 a1 a2 a3 a4 a5 a6 hr4 ↦ ?_
    exact cont st4 σ2 tp' tc' b hpc4 h4 ((f13.trans hf4).mono (by decide)) a1 a2 a3 a4 a5 a6 hr4

/-- **The node's digest becomes a token.** -/
theorem path_put (hmal : MallocSpec rt Sr) (hg : GrowVecsSpec rt Sr) (h : Path' recFrame [] σ' tp tc ts ks st.data) (hc : 8 * ks.length ≤ P.cS) (hts : 0 < ts.length) (ht : ts.length ≤ 2 ^ 30) (hs : (bp, bc) ∈ own1) (hy : 32 * (y + 1) ≤ bc)
    (hxl : xs.length = 32) (hx : BytesAt st.data.dmem (bp + BitVec.ofNat 64 (32 * y)) xs) (w96 : FrWord m0 96 K st.data) (w560 : FrWord m0 560 e.toNat st.data) (hpc : st.pc = Host.addrOf (k + 4120))
    (hbp : reg st.data .rbp = P.sp) (h15 : reg st.data .r15 = rr) (hbx : reg st.data .rbx = BitVec.ofNat 64 y) (h12 : reg st.data .r12 = bp) (hr : Reaches s0 st) (stop : ∀ st', StageStop (recStage k) s0 st' → Z st')
    (cont : PutEnd (fun σ2 tp' tc' ts' m ↦ Path' recFrame [] σ2 tp' tc' ts' ks m) k m0 st.data.dmem P.sp rr e K P.c ts xs s0 (Go Z)) : Go Z st := by
  have hfr : recFrame = 7816 := rfl
  have hS8 : recFrame + 8 ≤ S := by omega
  have hSr : Sr + (recFrame + 8) ≤ S := by omega
  have hk := h.kept
  obtain ⟨g, hg'⟩ : ∃ g, g = gh (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [gotAddr "malloc", P.sp, rr, BitVec.ofNat 64 y, bp] := ⟨_, rfl⟩
  have hA : WideAt m0 recFrame [(gotAddr "malloc", 8)] p4120 g := by rw [hg']; rfl
  have b1 : ∀ {d : MachineData}, (p4120.envAt k g d).base 1 = gotAddr "malloc" := fun {d} ↦ wide_base' (i := 0) (r := (gotAddr "malloc", 8)) hA rfl
  have v : (NativeRustcX64.Sym.var 19).eval (p4120.envAt k g st.data) = P.sp ∧ (NativeRustcX64.Sym.var 20).eval (p4120.envAt k g st.data) = rr ∧ (NativeRustcX64.Sym.var 21).eval (p4120.envAt k g st.data) = BitVec.ofNat 64 y ∧
      (NativeRustcX64.Sym.var 22).eval (p4120.envAt k g st.data) = bp := by rw [hg']; exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨hEx, hgw⟩ := got_region H hk (l := "malloc") (by decide)
  refine wide_walk H hk hS8 hp q4120 hA hEx hpc (fun p hp' ↦ ?_) (fun w hw ↦ ?_) (fun p hp' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    ⟨rfl, trivial⟩ hr ⟨fun st1 hl1 hr1 ↦ ?_, trivial⟩
  · have hp' : p ∈ [(Reg64.rsp, NativeRustcX64.Sym.ptr 0 8), (.rbp, .var 19), (.r15, .var 20), (.rbx, .var 21), (.r12, .var 22)] := hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl
    · refine hk.rsp.trans ((wide_ptr hA 0).trans ?_).symm
      simp [slot]
    · exact hbp.trans v.1.symm
    · exact h15.trans v.2.1.symm
    · exact hbx.trans v.2.2.1.symm
    · exact h12.trans v.2.2.2.symm
  · obtain rfl := List.mem_singleton.mp (show w ∈ [⟨1, 0, 8, .label "malloc"⟩] from hw)
    refine ⟨rfl, ?_⟩
    show WordAt _ ((p4120.envAt k g st.data).base 1 + _) 8 _
    rw [b1]
    exact hgw
  · obtain rfl := List.mem_singleton.mp (show p ∈ [("malloc@GOTPCREL", 1)] from hp')
    exact b1
  obtain ⟨hk1, hf1, hx1⟩ := wide_leaf (f' := recFrame + 8) (o := 0) (lim := [(0, 0, 8)]) H hAr hk (by omega) hS8 hA hEx hl1 rfl (by omega) rfl fun p hp' ↦ by
    obtain rfl := List.mem_singleton.mp hp'
    exact .inl ⟨rfl, by decide⟩
  have hs1 := ownSame_off (fun q hq ↦ hx1 q hq fun p hp' i r e ↦ by
    obtain rfl := List.mem_singleton.mp hp'
    cases e) (off_stack H hk)
  have hdi1 : (reg st1.data .rdi).toNat = 32 := by rw [leaf_reg hl1 (v := .lit 32) rfl]; rfl
  refine lib_step (hmal σ') hl1.2.2.1 ⟨hk1.rtPre H (by omega) hSr, by rw [hdi1]; decide, hk1.rule H (by decide) (by omega)⟩ hr1 fun st2 hpc2 hsp2 hq2 hr12 hr2 ↦ ?_
  have hret2 : retOf st1.data = Host.addrOf (k + (4123 + 1)) := hl1.2.2.2
  obtain ⟨⟨σ2, hal⟩, hdf2⟩ := hq2
  rw [hdi1] at hal
  obtain ⟨hf2, hs2, hsv2, hcase⟩ := alloc_back H hAr hk1 (by omega) hSr hal hdf2 (ProverAsm.Whir.Rec.OpenLater.rsp_ret hk1.rsp hsp2)
  have hpc2' := hpc2
  rw [hret2] at hpc2
  obtain ⟨b, hb⟩ : ∃ b, b = reg st2.data .rax := ⟨_, rfl⟩
  rw [← hb] at hcase
  have F2 : FrSame m0 recFrame (recFrame + 8 + 8) [(0, 8)] st.data.dmem st2.data.dmem := (hf1.trans hf2).mono (by decide)
  have O2 := hs1.trans hs2
  have r14 : reg st2.data .r14 = reg st.data .r14 := (hsv2 .r14 rfl).trans (leaf_reg hl1 (v := .reg .r14) rfl)
  let rs2 : List (BitVec 64) := [P.sp, b, 0, rr, 0, BitVec.ofNat 64 y, bp]
  have hA2 : Mid8At m0 [] p4124 (mg m0 st2.data [] rs2 []) := rfl
  let E2 := p4124.envAt k (mg m0 st2.data [] rs2 []) st2.data
  have regs2 : AllOf (fun p ↦ reg st2.data p.1 = p.2.eval E2) [(Reg64.rax, NativeRustcX64.Sym.var 19), (.rbp, .var 18), (.r15, .var 21), (.rbx, .var 23), (.r12, .var 24)] :=
    ⟨hb.symm, (hsv2 .rbp rfl).trans ((leaf_reg hl1 (v := .var 19) rfl).trans v.1), (hsv2 .r15 rfl).trans ((leaf_reg hl1 (v := .var 20) rfl).trans v.2.1), (hsv2 .rbx rfl).trans ((leaf_reg hl1 (v := .var 21) rfl).trans v.2.2.1),
      (hsv2 .r12 rfl).trans ((leaf_reg hl1 (v := .var 22) rfl).trans v.2.2.2), trivial⟩
  have qz : ∀ {c : Bool}, (SBool.cmp .eq .W64 (.bin .and .W64 (.var 19) (.var 19)) (.lit 0)).eval E2 = c → (c = true ↔ b = 0) := fun {c} hc ↦ by
    rw [← hc]
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 b b) 0 = true ↔ _
    rw [and_same]
    simp [CmpOp.apply, low, Width.bits]
  rcases hcase with ⟨h0, hk2⟩ | ⟨h0, -, hno, hk2⟩
  · refine mid_walk8 H hAr (Mid.start (L := []) (R := []) hk2) hS8 hp q4124 hA2 extra_nil .nil hpc2 (us := []) (os := []) rfl rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl regs2 trivial trivial trivial ⟨trivial, trivial, trivial⟩ (.refl st2)
      ⟨fun st3 hl3 hr3 ↦ ?_, fun st3 hl3 _ ↦ absurd ((qz hl3.2.1.1).mpr h0) (by decide), trivial⟩
    obtain ⟨hM3, -⟩ := mid_leaf8 (f' := recFrame) (o := 8) (lim := []) H hAr (Mid.start (L := []) (R := []) hk2) hS8 hA2 extra_nil .nil (fun _ h ↦ absurd h List.not_mem_nil) hl3 rfl (by omega) rfl rfl trivial
    exact refused_digest H hAr hp hSr0 hM3.kept hl3.2.2 hr3 fun st4 hx h24 ↦ Eventually.done _ (stop _ (rec_lib (fails := (· = 0)) site_digest rfl hr1 hl1.2.2.1 hret2 hr12 hpc2' hsp2 (hb ▸ h0) h24 hx))
  · have h2 : Path' recFrame [(b, 32)] σ2 tp tc ts ks st2.data := h.still hk2 F2 O2 (by decide) hc r14
    refine mid_walk8 H hAr (Mid.start (L := []) (R := []) h2.kept) hS8 hp q4124 hA2 extra_nil .nil hpc2 (us := []) (os := []) rfl rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl regs2 trivial trivial trivial ⟨trivial, trivial, trivial⟩ hr2
      ⟨fun st3 hl3 _ ↦ absurd ((qz hl3.2.1.1).mp rfl) h0, fun st3 hl3 hr3 ↦ ?_, trivial⟩
    obtain ⟨h3, hf3, hs3⟩ := h2.leaf (f' := recFrame) (o := 8) (lim := []) H hAr hS8 hc hA2 extra_nil .nil hl3 rfl (by omega) rfl rfl rfl trivial
    have f13 := F2.trans hf3
    have hx3 : BytesAt st3.data.dmem (bp + BitVec.ofNat 64 (32 * y)) xs := fun i hi ↦ by
      have hi' : i < 32 := hxl ▸ hi
      have hq : InRange bp bc (bp + BitVec.ofNat 64 (32 * y) + BitVec.ofNat 64 i) := by rw [HeapWalk.shift_add]; exact inRange_lt' (by omega)
      rw [← hx i hi]
      exact (hs3 (bp, bc) (List.mem_cons_of_mem _ (by simp [hs])) _ hq).trans (O2 (bp, bc) (List.mem_cons_of_mem _ (by simp [hs])) _ hq)
    exact path_copy H hAr hp hSr0 hg h3 hc hts ht hs hy hxl hx3 (f13.frWord w96 (by decide) (by decide)) (f13.frWord w560 (by decide) (by decide)) hl3.2.2 (leaf_reg hl3 (v := .var 19) rfl) (leaf_reg hl3 (v := .var 18) rfl)
      (leaf_reg hl3 (v := .var 21) rfl) (leaf_reg hl3 (v := .var 23) rfl) (leaf_reg hl3 (v := .var 24) rfl) hr3 stop fun st4 σ4 tp' tc' b' a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 ↦ cont st4 σ4 tp' tc' b' a0 a1 ((f13.trans a2).mono (by decide)) a3 a4 a5 a6 a7 a8 a9

end

end

#guard_axioms path_put

end ProverAsm.Whir.Rec.OpenFirst
