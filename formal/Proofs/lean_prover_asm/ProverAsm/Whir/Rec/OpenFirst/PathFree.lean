module

public import ProverAsm.Whir.Rec.OpenFirst.PathFreeWalks
public import ProverAsm.Whir.Rec.Rounds.FreeWalk
public import ProverAsm.Whir.Rec.OpenFirst.Mid
import ProverX64V3Clmul.Whir.Open.HeapWalk.Block
import ProverAsm.Heavy

/-!
# The openings of level 0: a block that the code frees if its capacity is not 0 (x86-64)

- `Drop`: a state in a chain of such frees, against the state `mA` at the chain's start: the blocks that are still held, the frame, and RBX and R14.
- `drop_opt`: a walk with the template `tF`, over the `free` or past it. Where the capacity is 0 there is no block.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit
open ProverAsm.Whir.Rec.Rounds (walk_free walk_skip rg)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The block of `n` bytes at `p`, or none where its capacity `c` is 0. -/
def optB (c : Nat) (p : BitVec 64) (n : Nat) : List (BitVec 64 × Nat) := if c = 0 then [] else [(p, n)]

/-- **A state in a chain of frees** that began at `mA`. `L`: the ranges of the frame that the chain writes; `own`: the blocks that are still held. -/
structure Drop [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64) (m0 : MachineData)
    (lines : Nat → BitVec 64 × Nat) (mA : MachineData) (L : List (Nat × Nat)) (own : List (BitVec 64 × Nat)) (σ' : RtState) (m : MachineData) : Prop where
  kept : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines own m
  frame : FrSame m0 recFrame (recFrame + 8 + 8) L mA.dmem m.dmem
  same : OwnSame ((ps, proverStateBytes) :: own) mA.dmem m.dmem
  rbx : reg m .rbx = reg mA .rbx
  r14 : reg m .r14 = reg mA .r14

/-- What the two leaves have: their writes, RSP, and RBX and R14 as they were. -/
def dropOk (S0 S1 : SState) (lim : List (Nat × Nat × Nat)) (L : List (Nat × Nat)) : Bool :=
  (writesWithin S0 lim && (writesWithin S1 lim && frameLim recFrame lim)) && (within (frOf lim) L && ((rg S0 .rsp (.ptr 0 (8 : Nat)) && rg S1 .rsp (.ptr 0 (0 : Nat))) &&
    ((rg S0 .rbx (.reg .rbx) && rg S1 .rbx (.reg .rbx)) && (rg S0 .r14 (.reg .r14) && rg S1 .r14 (.reg .r14)))))

/-- The values of the template's variables. -/
def dg [Kraken.Labels] (m0 : MachineData) (c : Nat) (vals : List (BitVec 64)) : Nat → BitVec 64 := Rounds.gh (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) (gotAddr "free" :: BitVec.ofNat 64 c :: vals)

end

public section

private theorem rgv {S : SState} {r : Reg64} {v : NativeRustcX64.Sym} (h : rg S r v = true) : S.reg r = some v := by simpa [rg] using h

variable [Host] {rt : Runtime} {S Sr : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64} {m0 mA : MachineData} {k : Nat} {s0 st : MachineState}
  {lines : Nat → BitVec 64 × Nat} {L : List (Nat × Nat)}

theorem Drop.start {σ' : RtState} {own : List (BitVec 64 × Nat)} (h : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines own mA) : Drop rt S σ T pool wp tb cell sc blocks ps m0 lines mA L own σ' mA :=
  ⟨h, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, rfl, rfl⟩

/-- **A step that frees nothing.** -/
theorem Drop.step {σ1 σ2 : RtState} {own own' : List (BitVec 64 × Nat)} {m m' : MachineData} (h : Drop rt S σ T pool wp tb cell sc blocks ps m0 lines mA L own σ1 m)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ2 lines own' m') {L' : List (Nat × Nat)} (hf : FrSame m0 recFrame (recFrame + 8 + 8) L' m.dmem m'.dmem) (hL : within L' L = true)
    (hs : OwnSame ((ps, proverStateBytes) :: own') m.dmem m'.dmem) (hsub : ∀ b ∈ own', b ∈ own) (hb : reg m' .rbx = reg m .rbx) (h14 : reg m' .r14 = reg m .r14) :
    Drop rt S σ T pool wp tb cell sc blocks ps m0 lines mA L own' σ2 m' := by
  refine ⟨hk, (h.frame.trans hf).mono (List.all_eq_true.mpr fun r hr ↦ ?_), (h.same.sub fun b hb ↦ ?_).trans hs, hb.trans h.rbx, h14.trans h.r14⟩
  · rcases List.mem_append.mp hr with hr | hr
    · exact Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨r, hr, by simp⟩))
    · exact List.all_eq_true.mp hL r hr
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hsub b hb)

/-- **A block is freed if its capacity is not 0.** The words of the template are those of `mA`. -/
theorem drop_opt (hp : Placed recCode k) (hfree : FreeSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S) (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8)
    {σ1 : RtState} {c n : Nat} {p : BitVec 64} {own' : List (BitVec 64 × Nat)} (h : Drop rt S σ T pool wp tb cell sc blocks ps m0 lines mA L (optB c p n ++ own') σ1 st.data)
    {i ret cw : Nat} {os : List Nat} {vals : List (BitVec 64)} {jt : List (Nat × Nat)} {cuts : List Nat} {i0 : Nat} {S0 S1 : SState}
    (hwk : run recCode jt cuts (tF i ret cw os).i (tF i ret cw os).S = some [⟨[(.cmp .eq .W64 (.var 19) (.lit 0), true)], S0, .at i0⟩, ⟨[(.cmp .eq .W64 (.var 19) (.lit 0), false)], S1, .call "free" ret⟩])
    (hpc : st.pc = Host.addrOf (k + i)) (hr : Reaches s0 st) (hc : FrWord m0 cw c mA) (hl : os.length = vals.length) (hw : AllOf (fun q ↦ FrWord m0 q.1 q.2.toNat mA) (os.zip vals))
    (hcl : ((cw :: os).all fun o ↦ clear L o && Nat.ble (o + 8) 7832) = true) {lim : List (Nat × Nat × Nat)} (hok : dropOk S0 S1 lim L = true) {d : NativeRustcX64.Sym} (hdi : S1.reg .rdi = some d)
    (hd : d.eval ((tF i ret cw os).envAt k (dg m0 c vals) st.data) = p) {R : MachineState → Prop}
    (cont : ∀ st' σ', st'.pc = Host.addrOf (k + if c = 0 then i0 else ret) → Drop rt S σ T pool wp tb cell sc blocks ps m0 lines mA L own' σ' st'.data →
      (∀ r v, calleeSaved r = true → rg S0 r v = true → rg S1 r v = true → reg st'.data r = v.eval ((tF i ret cw os).envAt k (dg m0 c vals) st.data)) →
      (∀ o v, hasWord (tF i ret cw os) S0 0 (o + 8) v = true → hasWord (tF i ret cw os) S1 0 (o + 8) v = true → o + 8 ≤ recFrame → FrWord m0 o (v.eval ((tF i ret cw os).envAt k (dg m0 c vals) st.data)).toNat st'.data) →
      Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  have hc64 : c < 2 ^ 64 := hc.2 ▸ ProverX64V3Clmul.Whir.Open.word_lt _ _
  have hcn : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hc64
  unfold dropOk at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨w0, w1, hlim⟩, hL, ⟨r0, r1⟩, ⟨b0, b1⟩, ⟨e0, e1⟩⟩ := hok
  have at' : ∀ {o v : Nat}, o ∈ cw :: os → FrWord m0 o v mA → FrWord m0 o v st.data := fun hm hx ↦ by
    have := List.all_eq_true.mp hcl _ hm
    simp only [Bool.and_eq_true, Nat.ble_eq] at this
    exact h.frame.frWord hx this.1 (by omega)
  have hws : (tF i ret cw os).words = ((cw, NativeRustcX64.Sym.var 19) :: os.mapIdx fun j o ↦ (o, NativeRustcX64.Sym.var (20 + j))).map (fun w ↦ fw w.1 w.2) ++ [⟨1, 0, 8, .label "free"⟩] := by
    have e : ∀ (os : List Nat) (f : Nat → NativeRustcX64.Sym), (os.mapIdx fun j o ↦ fw o (f j)) = (os.mapIdx fun j o ↦ (o, f j)).map fun w ↦ fw w.1 w.2 := fun os f ↦ List.ext_getElem (by simp) fun i h1 h2 ↦ by simp
    show fw cw (.var 19) :: (os.mapIdx fun j o ↦ fw o (.var (20 + j))) ++ _ = _
    rw [e, List.map_cons]
  have hwords : ∀ w ∈ (cw, NativeRustcX64.Sym.var 19) :: os.mapIdx fun j o ↦ (o, NativeRustcX64.Sym.var (20 + j)), WordAt st.data.dmem (slot m0 recFrame w.1) 8 (w.2.eval ((tF i ret cw os).envAt k (dg m0 c vals) st.data)).toNat := fun w hm ↦ by
    rcases List.mem_cons.mp hm with rfl | hm
    · show WordAt _ _ 8 (BitVec.ofNat 64 c).toNat
      rw [hcn]
      exact at' List.mem_cons_self hc
    · obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp hm
      have e : (NativeRustcX64.Sym.var (20 + j)).eval ((tF i ret cw os).envAt k (dg m0 c vals) st.data) = vals[j]'(hl ▸ hj) := by
        show Rounds.gh _ _ (20 + j) = _
        unfold Rounds.gh
        rw [ite_eq_right (by omega), show 20 + j - 18 = j + 2 by omega]
        exact List.getD_eq_getElem vals 0 (hl ▸ hj)
      have hz : (os[j], vals[j]'(hl ▸ hj)) ∈ os.zip vals := List.mem_iff_getElem.mpr ⟨j, by rw [List.length_zip, ← hl]; omega, List.getElem_zip⟩
      have hq : (fun q : Nat × BitVec 64 ↦ FrWord m0 q.1 q.2.toNat mA) (os[j], vals[j]'(hl ▸ hj)) := mem_of_allOf hw hz
      have hq := at' (List.mem_cons_of_mem _ (List.getElem_mem hj)) hq
      rw [← e] at hq
      exact hq
  have a1 : (tF i ret cw os).rs = [(17, recFrame + 16), (18, 8)] := rfl
  have a2 : (tF i ret cw os).bounds = ([] : List Nat).map fun o ↦ alignFactAt 0 (o + 8) 16 := rfl
  have a3 : (tF i ret cw os).regs = (.rsp, .ptr 0 8) :: ([] : List (Reg64 × NativeRustcX64.Sym)) := rfl
  have a4 : (tF i ret cw os).aliases = [] := rfl
  have a5 : (tF i ret cw os).vregs = [] := rfl
  have a6 : (tF i ret cw os).labels = [("free@GOTPCREL", 1)] := rfl
  have a7 : (tF i ret cw os).ret = ret := rfl
  have hpc : st.pc = Host.addrOf (k + (tF i ret cw os).i) := hpc
  have hz : Rounds.gh (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) (gotAddr "free" :: BitVec.ofNat 64 c :: vals) 19 = BitVec.ofNat 64 c := rfl
  generalize tF i ret cw os = A at *
  unfold dg at *
  by_cases h0 : c = 0
  · subst h0
    refine walk_skip (ws := (cw, .var 19) :: os.mapIdx fun j o ↦ (o, .var (20 + j))) hp (by omega) H hAr h.kept a1 a6 a4 a5 [] a2 (fun _ h ↦ absurd h List.not_mem_nil) hws a3 hwk a7 hpc hr
      (fun p hp ↦ absurd hp List.not_mem_nil) hwords hz w0 hlim (rgv r0) fun st' h1 h2 h3 h4 h5 h6 h7 ↦ ?_
    exact cont st' σ1 h1 (h.step h2 h3 hL h4 (fun _ h ↦ h) (h5 _ _ (rgv b0)) (h5 _ _ (rgv e0))) (fun r v _ hv _ ↦ h5 r v (rgv hv)) (fun o v hv _ ho ↦ h6 o v hv ho) h7
  · have eo : optB c p n ++ own' = (p, n) :: own' := by unfold optB; rw [ite_eq_right h0]; rfl
    rw [eo] at h
    have hnd := own_nodup h.kept.own h.kept.la
    obtain ⟨n1, n2⟩ := List.nodup_cons.mp hnd
    refine walk_free (ws := (cw, .var 19) :: os.mapIdx fun j o ↦ (o, .var (20 + j))) hp hfree hSr H hAr h.kept a1 a6 a4 a5 [] a2 (fun _ h ↦ absurd h List.not_mem_nil) hws a3 hwk a7 hpc hr
      (fun p hp ↦ absurd hp List.not_mem_nil) hwords (fun hx ↦ h0 (by rw [← hcn, ← hz, hx]; rfl)) w1 hlim (rgv r1) hdi List.mem_cons_self hd
      (fun b hb ↦ ⟨List.mem_cons_of_mem _ hb, fun e ↦ n1 (e ▸ hb)⟩) n2 fun st' σ' h1 h2 h3 h4 h5 h6 h7 ↦ ?_
    exact cont st' σ' (by rw [ite_eq_right h0]; exact h1) (h.step h2 h3 hL h4 (fun _ h ↦ List.mem_cons_of_mem _ h) (h5 _ _ rfl (rgv b1)) (h5 _ _ rfl (rgv e1))) (fun r v hc _ hv ↦ h5 r v hc (rgv hv))
      (fun o v _ hv ho ↦ h6 o v hv ho) h7

end

end ProverAsm.Whir.Rec.OpenFirst
