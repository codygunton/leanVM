module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.At
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.RunRead
public import ProverX64V3Clmul.Hints.Words
public import Elf.X64.Sym.Cfg.Cut

/-!
# Walks of `prove_layer` from known words (x86-64)

A walk that reads words of the frame, of the claim, of the witness or of a block gets their values as variables: `VEnv` is the environment of `LEnv` with variables, `vS` the symbolic state with the registers and the words that are
known. So what the walk leaves is a term in the variables, and its value is by `rfl`.

- `vS_match`: the state is what `vS` describes;
- `AtL.go`: the walk, with the run; `AtL.div`: a division, which the walks do not follow.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open LeanVM.Parameters LeanVM.Protocol.Compile

@[expose] public section

/-- `LEnv` with the variables `vs`. -/
def VEnv (m : MachineData) (c : DispCtx) (rs : List (BitVec 64 × Nat)) (ro : List Nat) (vs : Nat → BitVec 64) (ret : BitVec 64 := 0) : Env :=
  { Env.ofMachine m ((c.base, 74480) :: rs) vs ret with roRegions := ro }

/-- The variables' values, in order. -/
def vals (l : List (BitVec 64)) (j : Nat) : BitVec 64 := l.getD j 0

/-- The symbolic state: the frame and regions of the sizes `ss`, the read-only ones `ro`, the registers `known`, the words `ws`. -/
def vS (ss ro : List Nat) (known : List (Reg64 × Sym)) (ws : List Write) (lb : List (Label × Nat) := []) (al : List (Sym × Nat × Int) := []) : SState :=
  { initRo ro (74480 :: ss) known lb [] al with known := ws }

end

public section

section
variable [Kraken.Labels] {c : DispCtx} {m : MachineData} {rs : List (BitVec 64 × Nat)} {ss ro : List Nat} {vs : Nat → BitVec 64} {ret : BitVec 64} {known : List (Reg64 × Sym)} {ws : List Write}
  {lb : List (Label × Nat)} {al : List (Sym × Nat × Int)}

/-- **The state is what `vS` describes**, from its registers and its words. -/
theorem vS_match (hs : RegionsOk ss rs) (hk : ∀ p ∈ known, m.regs.get64 p.1 = p.2.eval (VEnv m c rs ro vs ret))
    (hw : ∀ w ∈ ws, WordAt m.dmem ((VEnv m c rs ro vs ret).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (VEnv m c rs ro vs ret)).toNat)
    (hlb : ∀ p ∈ lb, (VEnv m c rs ro vs ret).base p.2 = (Kraken.Labels.label! p.1).toBitVec)
    (hal : ∀ p ∈ al, p.1.eval (VEnv m c rs ro vs ret) = (VEnv m c rs ro vs ret).base p.2.1 + BitVec.ofInt 64 p.2.2) : Match (VEnv m c rs ro vs ret) (vS ss ro known ws lb al) m := by
  have h0 : Match (VEnv m c rs ro vs ret) (initRo ro (74480 :: ss) known lb [] al) m :=
    match_ofMachine_ro ⟨rfl, hs⟩ (Cfg.allOf_of_forall hk) (Cfg.allOf_of_forall hlb) trivial (Cfg.allOf_of_forall hal)
  have hkn : ∀ w ∈ ws, ∀ i < w.n, m.dmem.get? ((VEnv m c rs ro vs ret).base w.r + BitVec.ofNat 64 (w.off + i)) = some (Sym.byteOf (w.v.eval (VEnv m c rs ro vs ret)) i) := fun w hw' i hi ↦ by
    have h := ProverX64V3Clmul.Hints.get?_of_wordAt (hw w hw') hi
    rw [Prove.add_add_ofNat, ← ProverX64V3Clmul.Hints.byteOf_eq'] at h
    exact h
  exact { h0 with known := hkn }

/-- The environment is well formed: the regions past the frame are data memory off it, and a written one is apart from each other. -/
theorem LSt.wfV {r : Nat} {X : BitVec 64 → Prop} {dr : List (Nat × Nat)} {m0 : MachineData} {σ : RtState} (h : LSt c r X dr m0 σ m) (hrs : ∀ e ∈ rs, Reg1 c m e)
    (hap : ∀ i j a b, rs[i]? = some a → rs[j]? = some b → i ≠ j → i + 1 ∉ ro → Apart a.1 a.2 b.1 b.2) : (VEnv m c rs ro vs ret).WFRo := by
  have hfN : NoWrap c.base 74480 := h.fr.frame_nw
  have hget : ∀ {i : Nat} {b : BitVec 64} {n : Nat}, (VEnv m c rs ro vs ret).regions[i]? = some (b, n) → (i = 0 ∧ b = c.base ∧ n = 74480) ∨ ∃ j, i = j + 1 ∧ rs[j]? = some (b, n) := by
    intro i b n hi
    cases i with
    | zero =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (c.base, 74480) = _ from hi))
      exact .inl ⟨rfl, rfl, rfl⟩
    | succ j => exact .inr ⟨j, rfl, hi⟩
  refine ⟨fun i b n hi ↦ ?_, fun i b n hi ↦ ?_, fun i i' b b' n n' hr hne hi hi' ↦ ?_⟩
  · rcases hget hi with ⟨-, rfl, rfl⟩ | ⟨j, -, hj⟩
    · exact hfN
    · exact (hrs _ (List.mem_of_getElem? hj)).2.2.1
  · rcases hget hi with ⟨-, rfl, rfl⟩ | ⟨j, -, hj⟩
    · exact fun j hj ↦ (h.stk _ (h.fr.frame_stack hj)).1
    · exact (hrs _ (List.mem_of_getElem? hj)).2.1
  · rcases hget hi with ⟨rfl, rfl, rfl⟩ | ⟨j, rfl, hj⟩
    · rcases hget hi' with ⟨rfl, -, -⟩ | ⟨j', -, hj'⟩
      · exact absurd rfl hne
      · obtain ⟨hpos, -, hN, hoff⟩ := hrs _ (List.mem_of_getElem? hj')
        exact apart_of_off hN hfN hpos (by decide) hoff
    · rcases hget hi' with ⟨rfl, rfl, rfl⟩ | ⟨j', rfl, hj'⟩
      · obtain ⟨hpos, -, hN, hoff⟩ := hrs _ (List.mem_of_getElem? hj)
        exact Or.symm (apart_of_off hN hfN hpos (by decide) hoff)
      · exact hap j j' _ _ hj hj' (fun e ↦ hne (by rw [e])) hr

end

section
variable [Host] {k : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {i : Nat} {st : MachineState}

omit [Host] in
/-- All regions past the frame are only read. -/
theorem ap_ro {rs : List (BitVec 64 × Nat)} {ro : List Nat} (h : ∀ j < rs.length, j + 1 ∈ ro) : ∀ i j a b, rs[i]? = some a → rs[j]? = some b → i ≠ j → i + 1 ∉ ro → Apart a.1 a.2 b.1 b.2 :=
  fun i _ _ _ hi _ _ hr ↦ absurd (h i (List.getElem?_eq_some_iff.mp hi).1) hr

/-- **A walk from a place**, its registers and words known. -/
theorem AtL.go {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} (hp : Placed code k) (he : LEntry c) (H : AtL k c lines bl sp' pf' pv σc i st)
    (rs : List (BitVec 64 × Nat)) (ro : List Nat) (vs : Nat → BitVec 64) (ret : BitVec 64) {ss : List Nat} {known : List (Reg64 × Sym)} {ws : List Write} {lb : List (Label × Nat)} {al : List (Sym × Nat × Int)}
    {dead : List (SBool × Bool)} {Ts : List To}
    (hw : ∃ lv, run code jt cuts i (vS ss ro ((.rsp, .ptr 0 16) :: known) ws lb al) = some lv ∧ lv.all (fun lf ↦ deadLf dead lf || Ts.any (·.ok lf)) = true) (hs : RegionsOk ss rs)
    (hrs : AllOf (Reg1 c.dc st.data) rs) (hap : ∀ i j a b, rs[i]? = some a → rs[j]? = some b → i ≠ j → i + 1 ∉ ro → Apart a.1 a.2 b.1 b.2)
    (hk : AllOf (fun p ↦ reg st.data p.1 = p.2.eval (VEnv st.data c.dc rs ro vs ret)) known)
    (hws : AllOf (fun w ↦ WordAt st.data.dmem ((VEnv st.data c.dc rs ro vs ret).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (VEnv st.data c.dc rs ro vs ret)).toNat) ws)
    (hlb : AllOf (fun p ↦ (VEnv st.data c.dc rs ro vs ret).base p.2 = (Kraken.Labels.label! p.1).toBitVec) lb)
    (hal : AllOf (fun p ↦ p.1.eval (VEnv st.data c.dc rs ro vs ret) = (VEnv st.data c.dc rs ro vs ret).base p.2.1 + BitVec.ofInt 64 p.2.2) al)
    (hd : AllOf (fun p ↦ p.1.eval (VEnv st.data c.dc rs ro vs ret) ≠ p.2) dead)
    (hret : AllOf (fun T ↦ T.stop.RetOk (VEnv st.data c.dc rs ro vs ret) k) Ts) (hB : AllOf (fun T ↦ ∀ q, T.Heap (VEnv st.data c.dc rs ro vs ret) q → Ours c bl q) Ts)
    {R : MachineState → Prop} (cont : AllOf (fun T ↦ ∀ st', Went k c lines bl sp' pf' pv σc (VEnv st.data c.dc rs ro vs ret) T st st' → Base c lines bl sp' pf' pv σc T.rsp st'.data → Eventually (step1 Host.exe) R st') Ts) :
    Eventually (step1 Host.exe) R st := by
  have L := H.run.lst he H.rsp H.df
  refine H.run.goD hp he H.rsp H.df H.pc (env := VEnv st.data c.dc rs ro vs ret) rfl rfl rfl (L.wfV (fun e he ↦ mem_of_allOf hrs he) hap)
    (vS_match hs (fun p hp ↦ ?_) (fun w hw ↦ mem_of_allOf hws hw) (fun p hp ↦ mem_of_allOf hlb hp) fun p hp ↦ mem_of_allOf hal hp) (fun p hp ↦ mem_of_allOf hd hp) hw (fun T hT ↦ mem_of_allOf hret hT)
    (fun T hT ↦ mem_of_allOf hB hT) fun T hT st' W ↦ mem_of_allOf cont hT st' W (W.base he H.toBase (mem_of_allOf hB hT))
  rcases List.mem_cons.mp hp with rfl | hp
  · exact H.rsp
  · exact mem_of_allOf hk hp

/-- **A division at a place.** -/
theorem AtL.div {code : List Directive} (hp : Placed code k) (he : LEntry c) (H : AtL k c lines bl sp' pf' pv σc i st) {w : Width} (hw : w = .W32 ∨ w = .W64) {r : Reg64} (hc : code[i]? = some (divDir w r))
    (hdx : low w (reg st.data .rdx) = 0) (hb : low w (reg st.data r) ≠ 0) {R : MachineState → Prop}
    (cont : ∀ st', AtL k c lines bl sp' pf' pv σc (i + 1) st' → (∀ q, st'.data.dmem.get? q = st.data.dmem.get? q) → reg st'.data .rax = udivW w (reg st.data .rax) (reg st.data r) →
      reg st'.data .rdx = umodW w (reg st.data .rax) (reg st.data r) → (∀ r', r' ≠ .rax → r' ≠ .rdx → reg st'.data r' = reg st.data r') → Reaches st st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  let env : Env := Env.ofMachine st.data [] (vals [udivW w (reg st.data .rax) (reg st.data r), umodW w (reg st.data .rax) (reg st.data r)])
  have hm : Match env (init []) st.data := match_ofMachine trivial trivial trivial trivial trivial
  obtain ⟨d, pc⟩ := st
  have hpc : pc = Host.addrOf (k + i) := H.pc
  subst hpc
  refine (eventually_reaches (step_div hw (placed_infix hp hc) hm hdx hb (i := 0) (j := 1) rfl rfl)).bind fun st' ⟨⟨h1, h2⟩, hre⟩ ↦ ?_
  have hd : ∀ q, st'.data.dmem.get? q = d.dmem.get? q := fun q ↦ h2.outside q fun r' b n hb ↦ by cases r' <;> cases hb
  have hr : ∀ r', r' ≠ .rax → r' ≠ .rdx → reg st'.data r' = reg d r' := fun r' n1 n2 ↦ h2.regs r' (.reg r') (by cases r' <;> first | rfl | exact absurd rfl n1 | exact absurd rfl n2)
  have hR : LRun c lines bl sp' pf' pv σc st'.data := H.run.write he (fun q hq ↦ by rw [hd]; exact hq) (Wk := fun _ ↦ False) (fun q _ ↦ hd q) fun _ h ↦ h.elim
  refine cont st' ⟨⟨(hr .rsp (by decide) (by decide)).trans H.rsp, (hr .rbp (by decide) (by decide)).trans H.rbp, h2.df.trans H.df, fun p hp ↦ (H.saved p hp).of_agree fun i _ ↦ hd _, hR⟩, h1⟩ hd
    (h2.regs .rax _ rfl) (h2.regs .rdx _ rfl) hr hre

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.vS_match
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.AtL.go
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.AtL.div
