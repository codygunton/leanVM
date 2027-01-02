module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Step

/-!
# A place in the body of `prove_layer` (x86-64)

- `FWs`: words of the frame, by their offsets from the frame's base (`16` more than the code's `o(%rsp)`);
- `AtL`: the run at a directive: RSP, RBP, the saved registers, and the run so far; `AtCall`: the same at a callee's entry;
- `AtL.go`: a walk from a place; `Went.at`, `Went.call`: the next place or a callee's entry; `AtCall.back`: the place after a call.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Contract.Prove.Cut (Saved)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverAsm.Contract.Bus.Rows (rbpSlots)
open LeanVM.Parameters LeanVM.Protocol.Compile

@[expose] public section

/-- **Words of the frame**, each at its offset from the frame's base. -/
def FWs (c : LCall) (d : DataMem) (ws : List (Nat × BitVec 64)) : Prop := ∀ p ∈ ws, WordAt d (c.l + BitVec.ofNat 64 p.1) 8 p.2.toNat

/-- None of the words is in the ranges `dr`. -/
def offW (dr : List (Nat × Nat)) (ws : List (Nat × BitVec 64)) : Prop := ∀ p ∈ ws, p.1 + 8 ≤ 74480 ∧ ∀ ab ∈ dr, p.1 + 8 ≤ ab.1 ∨ ab.2 ≤ p.1

/-- What a place and a callee's entry share: RSP at the frame's offset `r`, RBP, the saved registers, the run. -/
structure Base [Kraken.Labels] (c : LCall) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (sp' : Sponge) (pf' : List UInt8) (pv : VecHdr) (σc : RtState) (r : Nat) (d : MachineData) : Prop where
  rsp : rspOf d = c.l + BitVec.ofNat 64 r
  rbp : reg d .rbp = rspOf c.m0 - 8#64
  df : d.df = false
  saved : Saved (rbpSlots c.m0) c.m0 d.dmem
  run : LRun c lines bl sp' pf' pv σc d

/-- **The run at directive `i`.** -/
structure AtL [Host] (k : Nat) (c : LCall) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (sp' : Sponge) (pf' : List UInt8) (pv : VecHdr) (σc : RtState) (i : Nat) (st : MachineState) : Prop
    extends Base c lines bl sp' pf' pv σc 16 st.data where
  pc : st.pc = Host.addrOf (k + i)

/-- **The run at the entry of `l`**, called before directive `i`. -/
structure AtCall [Host] (k : Nat) (c : LCall) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (sp' : Sponge) (pf' : List UInt8) (pv : VecHdr) (σc : RtState) (l : Label) (i : Nat) (st : MachineState) : Prop
    extends Base c lines bl sp' pf' pv σc 8 st.data where
  pc : st.pc = Kraken.label! l
  ret : retOf st.data = Host.addrOf (k + i)

end

public section

section
variable [Kraken.Labels] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc σ2 : RtState} {d d' : MachineData} {r r' : Nat}

omit [Kraken.Labels] in
theorem FWs.sub {d : DataMem} {ws ws' : List (Nat × BitVec 64)} (h : FWs c d ws) (hs : ∀ p ∈ ws', p ∈ ws) : FWs c d ws' := fun p hp ↦ h p (hs p hp)

omit [Kraken.Labels] in
theorem FWs.append {d : DataMem} {ws ws' : List (Nat × BitVec 64)} (h : FWs c d ws) (h' : FWs c d ws') : FWs c d (ws ++ ws') := fun p hp ↦ (List.mem_append.mp hp).elim (h p) (h' p)

omit [Kraken.Labels] in
theorem FWs.cons {d : DataMem} {ws : List (Nat × BitVec 64)} {o : Nat} {v : BitVec 64} (hv : WordAt d (c.l + BitVec.ofNat 64 o) 8 v.toNat) (h : FWs c d ws) : FWs c d ((o, v) :: ws) := fun p hp ↦
  (List.mem_cons.mp hp).elim (fun e ↦ e ▸ hv) (h p)

omit [Kraken.Labels] in
theorem FWs.nil {d : DataMem} : FWs c d [] := fun _ h ↦ absurd h List.not_mem_nil

/-- Words off the written ranges stay. -/
theorem FWs.keep {X : BitVec 64 → Prop} {dr : List (Nat × Nat)} {ws : List (Nat × BitVec 64)} (h : FWs c d.dmem ws) (L : LSt c.dc r X dr d σ2 d') (ho : offW dr ws) : FWs c d'.dmem ws := fun p hp ↦
  L.word (ho p hp).1 (fun i hi ab hab hin ↦ by have := (ho p hp).2 ab hab; omega) (h p hp)

/-- **The saved registers stay** across what takes or writes nothing of the call's stack but in the frame. -/
theorem saved_keep' (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) (hs : Saved (rbpSlots c.m0) c.m0 d.dmem) {G D : BitVec 64 → Prop} {dr : List (Nat × Nat)}
    (L : LSt c.dc r (KeepBut c σc d.dmem G D) dr d σ2 d') (hG : ∀ q, G q ∨ D q → ¬scratchRet c.m0 c.N q ∨ InRange c.l 74480 q) : Saved (rbpSlots c.m0) c.m0 d'.dmem := fun p hp ↦ by
  obtain ⟨r1, r2, r3, r4, r5⟩ := he.rsp_toNat
  refine L.wordX (fun i hi ↦ ?_) (hs p hp)
  have hin : InRange c.base 48 (p.2 + BitVec.ofNat 64 i) := by
    simp only [rbpSlots, List.mem_cons, List.not_mem_nil, or_false] at hp
    show (_ - (_ - BitVec.ofNat 64 48)).toNat < 48
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> bv_omega
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hin
  have hsc : scratchRet c.m0 c.N (p.2 + BitVec.ofNat 64 i) := scratch_ret ((ProverX64V3Clmul.KeccakGkr.scratch_iff r1).mpr (by omega))
  have hl := he.l_ok.2.2.1
  have hnk : ¬skipK.Stk c.dc (p.2 + BitVec.ofNat 64 i) := fun hq ↦ by
    rw [he.stk_iff] at hq
    omega
  have hg : ¬(G (p.2 + BitVec.ofNat 64 i) ∨ D (p.2 + BitVec.ofNat 64 i)) := fun hq ↦ (hG _ hq).elim (fun h ↦ h hsc) fun h ↦ hnk (he.frameOk.1.frame_stk h)
  exact ⟨⟨h.stackMapped he hsc, fun ho ↦ h.fix_off he (.inl hsc) (.inl ho), hnk⟩, fun hq ↦ hg (.inl hq), fun hq ↦ hg (.inr hq)⟩

theorem saved_keep (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) (hs : Saved (rbpSlots c.m0) c.m0 d.dmem) {G D : BitVec 64 → Prop} {dr : List (Nat × Nat)}
    (L : LSt c.dc r (KeepBut c σc d.dmem G D) dr d σ2 d') (hG : ∀ q, G q ∨ D q → ¬scratchRet c.m0 c.N q) : Saved (rbpSlots c.m0) c.m0 d'.dmem := saved_keep' he h hs L fun q hq ↦ .inl (hG q hq)

/-- A byte of the run's blocks, of the result or of the scratch's blocks is none of the call's stack. -/
theorem ours_stk (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) {q : BitVec 64} (hq : Ours c bl q) : ¬scratchRet c.m0 c.N q :=
  hq.elim (fun hq ↦ (he.rsOff q (out_rs hq)).1) fun ⟨_, hb, hq⟩ ↦ (h.block_off he hb hq).1

/-- A byte of the transcript's object or of the proof's block is none of the call's stack. -/
theorem ps_stk (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) {q : BitVec 64} (hq : InRegions (pv.block 1) q ∨ InRange c.ps psSize q) : ¬scratchRet c.m0 c.N q := fun hs ↦
  h.obj_ps he (.inl hs) (hq.elim (fun ⟨b, hb, hin⟩ ↦ .inr ⟨b, List.mem_append_left _ (List.mem_append_left _ hb), hin⟩) .inl)

end

section
variable [Host] {k : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl bl' : List Region} {sp' sp2 : Sponge} {pf' pf2 : List UInt8} {pv pv2 : VecHdr} {σc σ2 : RtState} {i j : Nat} {st st' : MachineState}
  {l : Label} {T : To} {env : Env} {ws : List (Nat × BitVec 64)}

theorem Went.base (he : LEntry c) {r0 : Nat} (h : Base c lines bl sp' pf' pv σc r0 st.data) (hB : ∀ q, T.Heap env q → Ours c bl q)
    (W : Went k c lines bl sp' pf' pv σc env T st st') (hrb : env.regs .rbp = reg st.data .rbp := by rfl) : Base c lines bl sp' pf' pv σc T.rsp st'.data :=
  ⟨W.lst.rsp, W.rbp.trans (hrb.trans h.rbp), W.lst.df, saved_keep he h.run h.saved W.lst fun q hq ↦ ours_stk he h.run (hB q (hq.resolve_left id)), W.run⟩

/-- **The next place.** -/
theorem Went.at (he : LEntry c) (h : AtL k c lines bl sp' pf' pv σc i st) (hB : ∀ q, T.Heap env q → Ours c bl q)
    (W : Went k c lines bl sp' pf' pv σc env T st st') (hs : T.stop = .at j ∨ T.stop = .stuck j) (hr : T.rsp = 16) (hrb : env.regs .rbp = reg st.data .rbp := by rfl) : AtL k c lines bl sp' pf' pv σc j st' := by
  have b := W.base he h.toBase hB hrb
  have h' := W.stop
  rw [hr] at b
  rcases hs with hs | hs
  · rw [hs] at h'
    exact ⟨b, h'⟩
  · rw [hs] at h'
    exact ⟨b, h'⟩

/-- **A callee's entry.** -/
theorem Went.call (he : LEntry c) (h : AtL k c lines bl sp' pf' pv σc i st) (hB : ∀ q, T.Heap env q → Ours c bl q)
    (W : Went k c lines bl sp' pf' pv σc env T st st') (hs : T.stop = .call l j) (hr : T.rsp = 8) (hrb : env.regs .rbp = reg st.data .rbp := by rfl) : AtCall k c lines bl sp' pf' pv σc l j st' := by
  have b := W.base he h.toBase hB hrb
  have h' := W.stop
  rw [hr] at b
  rw [hs] at h'
  obtain ⟨p1, p2⟩ := h'
  exact ⟨b, p1, p2⟩

/-- Words written in the frame by a walk. -/
theorem Went.fw (W : Went k c lines bl sp' pf' pv σc env T st st') {o : Nat} {v : Sym} (h : (0, o, v) ∈ T.words) {x : BitVec 64} (hx : v.eval env = x) (e2 : env.regions[0]? = some (c.l, 74480) := by rfl) :
    WordAt st'.data.dmem (c.l + BitVec.ofNat 64 o) 8 x.toNat := by
  have h' := W.words _ h
  rw [show env.base (0, o, v).1 = c.l from Env.base_eq e2] at h'
  rw [← hx]
  exact h'

/-- The words that a walk wrote in the frame, with their values. -/
theorem Went.new (W : Went k c lines bl sp' pf' pv σc env T st st') (l : List (Nat × Sym)) (hl : ∀ p ∈ l, (0, p.1, p.2) ∈ T.words) (e2 : env.regions[0]? = some (c.l, 74480) := by rfl) :
    FWs c st'.data.dmem (l.map fun p ↦ (p.1, p.2.eval env)) := fun p hp ↦ by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact W.fw (hl q hq) rfl e2

/-- **The place after a call**, from the callee's effect. -/
theorem AtCall.back (he : LEntry c) (h : AtCall k c lines bl sp' pf' pv σc l j st) (hpc : st'.pc = retOf st.data) (hsv : ∀ r, calleeSaved r = true → reg st'.data r = reg st.data r)
    {G D : BitVec 64 → Prop} {dr : List (Nat × Nat)} (L : LSt c.dc 16 (KeepBut c σc st.data.dmem G D) dr st.data σ2 st'.data) (hG : ∀ q, G q ∨ D q → ¬scratchRet c.m0 c.N q)
    {lines' : Nat → BitVec 64 × Nat} (hR : LRun c lines' bl' sp2 pf2 pv2 σ2 st'.data) : AtL k c lines' bl' sp2 pf2 pv2 σ2 j st' :=
  ⟨⟨L.rsp, (hsv .rbp rfl).trans h.rbp, L.df, saved_keep he h.run h.saved L hG, hR⟩, hpc.trans h.ret⟩

end

/-! ## Values -/

section
variable [Kraken.Labels] {c : LCall} {m : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64}

theorem ev_ptr0 (o : Nat) : (Sym.ptr 0 (.ofNat o)).eval (LEnv m c.dc rs ro ret) = c.l + BitVec.ofNat 64 o := by
  show c.l + BitVec.ofInt 64 (o : Int) = _
  rw [BitVec.ofInt_natCast]

theorem ev_ptr {r : Nat} {b : BitVec 64} {n : Nat} (h : rs[r]? = some (b, n)) (o : Nat) : (Sym.ptr (r + 1) (.ofNat o)).eval (LEnv m c.dc rs ro ret) = b + BitVec.ofNat 64 o := by
  show Env.base _ (r + 1) + BitVec.ofInt 64 (o : Int) = _
  rw [Env.base_eq (b := b) (n := n) h, BitVec.ofInt_natCast]

theorem ev_load0 {o : Nat} {x : BitVec 64} (h : WordAt m.dmem (c.l + BitVec.ofNat 64 o) 8 x.toNat) : (Sym.load 0 o 8).eval (LEnv m c.dc rs ro ret) = x :=
  (ProverX64V3Clmul.Trace.eval_load (env := LEnv m c.dc rs ro ret) (r := 0) h).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])

theorem ev_load {r o n v : Nat} {b : BitVec 64} {sz : Nat} (hb : rs[r]? = some (b, sz)) (h : WordAt m.dmem (b + BitVec.ofNat 64 o) n v) : (Sym.load (r + 1) o n).eval (LEnv m c.dc rs ro ret) = BitVec.ofNat 64 v :=
  ProverX64V3Clmul.Trace.eval_load (env := LEnv m c.dc rs ro ret) (r := r + 1) (by rw [Env.base_eq (env := LEnv m c.dc rs ro ret) (r := r + 1) (b := b) (n := sz) hb]; exact h)

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Went.at
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.AtCall.back
