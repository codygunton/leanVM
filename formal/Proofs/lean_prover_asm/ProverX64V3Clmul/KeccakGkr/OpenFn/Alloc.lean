module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Vars
public import ProverX64V3Clmul.KeccakGkr.OpenFn.EqCall
public import ProverX64V3Clmul.KeccakGkr.Prove.Copy
import ProverAsm.Heavy

/-!
# The allocations of `open` (x86-64)

- `Lib`: the C library's contracts that the body uses, with a stack that fits below the frame;
- `OutL`: the end of a piece that starts at `s`: its own, or a refused allocation from `s`;
- `AtL.refused`: the code after a refused allocation, to `handle_error`;
- `AtCall.malloc`, `AtCall.calloc`, `AtCall.free`, `AtCall.memcpy`, `AtCall.memset`: a call from a callee's entry on; the refusal ends the piece;
- `AtL.got`: a runtime function's GOT slot, for the walk to its call.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Contract.Prove.Cut (allocOf stageOf RefusedExit)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt)
open ProverX64V3Clmul.Mle.EqTab (frameSize)
open ProverX64V3Clmul.Mle.FillTab (Disp Area stackFor)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.SlotWeights (live_disj)
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-- **The library**, with `S` bytes of stack. -/
structure Lib [Host] (c : OCall) (S : Nat) : Prop where
  fits : Fits c S
  malloc : MallocSpec c.rt S
  calloc : CallocSpec c.rt S
  memalign : PosixMemalignSpec c.rt S
  free : FreeSpec c.rt S
  memset : MemsetSpec c.rt S
  memcpy : MemcpySpec c.rt S

/-- **The end of a piece that starts at `s`**: `A`, or a refused allocation. -/
def OutL [Host] (k : Nat) (s : MachineState) (A : MachineState → Prop) (st : MachineState) : Prop := A st ∨ OpenRefused k s st

/-- `raw_vec::handle_error`. -/
abbrev hErrL : Label := "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error"

/-- At `handle_error`, called before `n`, with a layout's alignment `v`. -/
def toErr (n v : Nat) : To where
  stop := .call hErrL n
  rsp := 8
  regs := [(.rdi, .lit v)]
  fr := [(0, 840)]

/-- **The blocks `bl` have the same bytes** at `d'` as at `d`. -/
def BlSame (bl : List Region) (d d' : DataMem) : Prop := ∀ b ∈ bl, ∀ q, InRange b.1 b.2 q → d'.get? q = d.get? q

/-- The elements `f 0`, ..., `f (n - 1)` from `p`. -/
def EsF (dm : DataMem) (p : BitVec 64) (n : Nat) (f : Nat → E) : Prop := ∀ i < n, EAt dm (p + BitVec.ofNat 64 (24 * i)) (f i)

/-- **What a call of the library keeps**: the callee-saved registers, the frame but its ranges `dr`, the caller's bytes but those that it takes (`G`) and writes (`D`). -/
structure Kp [Kraken.Labels] (c : OCall) (σc : RtState) (dr : List (Nat × Nat)) (G D : BitVec 64 → Prop) (σ' : RtState) (st st' : MachineState) : Prop where
  regs : ∀ r, calleeSaved r = true → reg st'.data r = reg st.data r
  lst : LSt c.dc 16 (KeepBut c σc st.data.dmem G D) dr st.data σ' st'.data

end

public section

section
variable [Kraken.Labels] {c : OCall} {σc σ' : RtState} {dr : List (Nat × Nat)} {G D : BitVec 64 → Prop} {st st' : MachineState}

omit [Kraken.Labels] in
/-- None of the words is in the ranges, by the offsets alone. -/
theorem offW_of {ws : List (Nat × BitVec 64)} (h : ((ws.map (·.1)).all fun o ↦ decide (o + 8 ≤ 840) && dr.all fun ab ↦ decide (o + 8 ≤ ab.1) || decide (ab.2 ≤ o)) = true) : offW dr ws := fun p hp ↦ by
  have := List.all_eq_true.mp h p.1 (List.mem_map_of_mem hp)
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at this
  exact this

/-- **The bytes of a block of the run stay** across what takes or writes none of them. -/
theorem ORun.block_keep {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {m : MachineData} (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc m) {b : Region} (hb : b ∈ bl) {m' : MachineData} {σ2 : RtState} {r : Nat} {G D : BitVec 64 → Prop} {dr : List (Nat × Nat)}
    (L : LSt c.dc r (KeepBut c σc m.dmem G D) dr m σ2 m') {q : BitVec 64} (hq : InRange b.1 b.2 q) (hG : ¬G q) (hD : ¬D q) : m'.dmem.get? q = m.dmem.get? q := by
  have hoff := h.live_off (h.blocks b hb).1 hq
  refine (L.keep q ⟨⟨?_, fun ho ↦ hoff (.inl ho), fun hs ↦ (h.block_off he hb hq).1 (he.stk_ret hs)⟩, hG, hD⟩).1
  refine Classical.byContradiction fun hn ↦ hoff (.inr ?_)
  cases hq' : m.dmem.get? q <;> simp_all

/-- Blocks that the call does not take or write stay. -/
theorem Kp.bl {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} (h : Kp c σc dr G D σ' st st') (he : OEntry c) (R : ORun c lines bl sp' pf' pv σc st.data)
    {bl' : List Region} (hs : ∀ b ∈ bl', b ∈ bl) (ho : ∀ b ∈ bl', ∀ q, InRange b.1 b.2 q → ¬G q ∧ ¬D q) : BlSame bl' st.data.dmem st'.data.dmem := fun b hb q hq ↦
  R.block_keep he (hs b hb) h.lst hq (ho b hb q hq).1 (ho b hb q hq).2

omit [Kraken.Labels] in
theorem BlSame.trans {bl : List Region} {d d1 d2 : DataMem} (h : BlSame bl d d1) (h' : BlSame bl d1 d2) : BlSame bl d d2 := fun b hb q hq ↦ (h' b hb q hq).trans (h b hb q hq)

omit [Kraken.Labels] in
theorem BlSame.sub {bl bl' : List Region} {d d' : DataMem} (h : BlSame bl d d') (hs : ∀ b ∈ bl', b ∈ bl) : BlSame bl' d d' := fun b hb ↦ h b (hs b hb)

/-- **The moved arguments' blocks stay** as at the entry. -/
theorem ORun.held {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {m : MachineData} (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc m) (hs : ∀ b ∈ c.mv.taken, b ∈ bl)
    (w : BlSame c.mv.taken c.m0.dmem m.dmem) {m' : MachineData} {σ2 : RtState} {r : Nat} {G D : BitVec 64 → Prop} {dr : List (Nat × Nat)} (L : LSt c.dc r (KeepBut c σc m.dmem G D) dr m σ2 m')
    (hD : ∀ b ∈ c.mv.taken, ∀ q, InRange b.1 b.2 q → ¬G q ∧ ¬D q) : BlSame c.mv.taken c.m0.dmem m'.dmem :=
  w.trans fun b hb q hq ↦ h.block_keep he (hs b hb) L hq (hD b hb q hq).1 (hD b hb q hq).2

omit [Kraken.Labels] in
/-- A word of a block that stays. -/
theorem BlSame.word {bl : List Region} {d d' : DataMem} (h : BlSame bl d d') {p : BitVec 64} {m : Nat} (hb : (p, m) ∈ bl) {o n v : Nat} (ho : o + n ≤ m) (hw : WordAt d (p + BitVec.ofNat 64 o) n v) :
    WordAt d' (p + BitVec.ofNat 64 o) n v := hw.of_agree fun i hi ↦ by
  rw [Prove.add_add_ofNat]
  exact h _ hb _ (inRange_of_lt p (by omega))

omit [Kraken.Labels] in
/-- Elements of a block that stays. -/
theorem EsF.same {bl : List Region} {d d' : DataMem} {p : BitVec 64} {m n : Nat} {f : Nat → E} (h : EsF d p n f) (hs : BlSame bl d d') (hb : (p, m) ∈ bl) (hm : 24 * n ≤ m) : EsF d' p n f := fun i hi ↦ by
  obtain ⟨h1, h2, h3⟩ := h i hi
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, Prove.add_add_ofNat] at h2
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, Prove.add_add_ofNat] at h3
  refine ⟨hs.word hb (by omega) h1, ?_, ?_⟩
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, Prove.add_add_ofNat]; exact hs.word hb (by omega) h2
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, Prove.add_add_ofNat]; exact hs.word hb (by omega) h3

theorem Kp.fw (h : Kp c σc dr G D σ' st st') {ws : List (Nat × BitVec 64)} (hF : FWs c st.data.dmem ws)
    (ho : ((ws.map (·.1)).all fun o ↦ decide (o + 8 ≤ 840) && dr.all fun ab ↦ decide (o + 8 ≤ ab.1) || decide (ab.2 ≤ o)) = true := by rfl) : FWs c st'.data.dmem ws := hF.keep h.lst (offW_of ho)

omit [Kraken.Labels] in
/-- Word `i` of the list. -/
theorem FWs.get {d : DataMem} {ws : List (Nat × BitVec 64)} (h : FWs c d ws) (i : Nat) {o : Nat} {v : BitVec 64} (hi : ws[i]? = some (o, v)) : WordAt d (c.l + BitVec.ofNat 64 o) 8 v.toNat :=
  h (o, v) (List.mem_of_getElem? hi)

end

section
variable [Host] {k : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {i j : Nat} {st s : MachineState} {S : Nat}

theorem Went.fwKeep {env : Env} {T : To} {st' : MachineState} (W : Went k c lines bl sp' pf' pv σc env T st st') {ws : List (Nat × BitVec 64)} (hF : FWs c st.data.dmem ws)
    (ho : ((ws.map (·.1)).all fun o ↦ decide (o + 8 ≤ 840) && ((0, 16) :: T.fr).all fun ab ↦ decide (o + 8 ≤ ab.1) || decide (ab.2 ≤ o)) = true := by rfl) : FWs c st'.data.dmem ws :=
  hF.keep W.lst (offW_of ho)

/-- A register that a walk names. -/
theorem Went.reg {env : Env} {T : To} {st' : MachineState} (W : Went k c lines bl sp' pf' pv σc env T st st') {r : Reg64} {v : Sym} {x : BitVec 64} (h : (r, v) ∈ T.regs) (hx : v.eval env = x) : reg st'.data r = x :=
  (W.regs _ h).trans hx

/-- **The words that a walk wrote in the frame**, each with its value. -/
theorem Went.fws {env : Env} {T : To} {st' : MachineState} (W : Went k c lines bl sp' pf' pv σc env T st st') (l : List (Nat × Sym × BitVec 64)) (hl : ∀ p ∈ l, (0, p.1, p.2.1) ∈ T.words)
    (hx : AllOf (fun p ↦ p.2.1.eval env = p.2.2) l) (e2 : env.regions[0]? = some (c.l, 840) := by rfl) : FWs c st'.data.dmem (l.map fun p ↦ (p.1, p.2.2)) := fun p hp ↦ by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact W.fw (hl q hq) (mem_of_allOf hx hq) e2

/-- The blocks that a walk does not write stay. -/
theorem Went.blocks {env : Env} {T : To} {st' : MachineState} (W : Went k c lines bl sp' pf' pv σc env T st st') (he : OEntry c) (R : ORun c lines bl sp' pf' pv σc st.data) {bl' : List Region} (hs : ∀ b ∈ bl', b ∈ bl)
    (ho : ∀ b ∈ bl', ∀ q, InRange b.1 b.2 q → ¬T.Heap env q) : BlSame bl' st.data.dmem st'.data.dmem := fun b hb q hq ↦ R.block_keep he (hs b hb) W.lst hq id (ho b hb q hq)

theorem heap0 {T : To} (h : T.hp = []) {env : Env} {q : BitVec 64} : ¬T.Heap env q := fun ⟨x, hx, _⟩ ↦ by rw [h] at hx; cases hx

theorem ours0 {T : To} (h : T.hp = []) {env : Env} (q : BitVec 64) (hq : T.Heap env q) : Ours c bl q := absurd hq (heap0 h)

/-- **A GOT slot at a place**: a region of a walk, its word, and the alias by which the code names it. -/
theorem AtL.got (he : OEntry c) (H : AtL k c lines bl sp' pf' pv σc i st) {f : Label} (hf : f ∈ runtimeSyms) :
    Reg1 c.dc st.data (gotAddr f, 8) ∧ WordAt st.data.dmem (gotAddr f + BitVec.ofNat 64 0) 8 (Kraken.label! f).toBitVec.toNat := by
  obtain ⟨h1, h2⟩ := (H.run.lst he H.rsp H.df).regGot hf
  exact ⟨h1, by rw [show gotAddr f + BitVec.ofNat 64 0 = gotAddr f from BitVec.add_zero _]; exact h2⟩

/-- The alias of a GOT slot. -/
theorem got_al {env : Env} (f : Label) {l : Label} {r n : Nat} (hl : l = f ++ "@GOTPCREL") (h : env.regions[r]? = some (gotAddr f, n)) : (Sym.label l).eval env = env.base r + BitVec.ofInt 64 0 := by
  rw [Env.base_eq h, hl]
  exact (BitVec.add_zero _).symm

/-- **After a refused allocation**: the code comes to `handle_error` with a layout. -/
theorem AtL.refused (hp : Placed openCode k) (he : OEntry c) (H : AtL k c lines bl sp' pf' pv σc j st) (h0 : reg st.data .rax = 0) {jt : List (Nat × Nat)} {cuts : List Nat} {n v : Nat} (hv : (BitVec.ofNat 64 v) ≠ 0)
    (hw : ∃ lv, run openCode jt cuts j (vS [] [] [(.rsp, .ptr 0 16), (.rax, .lit 0)] []) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toErr n v].any (·.ok lf)) = true) :
    Eventually (step1 Host.exe) (fun st' ↦ RefusedExit st' ∧ Reaches st st') st := by
  refine H.go hp he [] [] (fun _ ↦ 0) (Host.addrOf (k + n)).toBitVec (known := [(.rax, .lit 0)]) hw trivial trivial (ap_ro (by simp)) ⟨h0, trivial⟩ trivial trivial trivial trivial ⟨rfl, trivial⟩
    ⟨(fun q h ↦ absurd h.choose_spec.1 List.not_mem_nil), trivial⟩ ⟨fun st' W _ ↦ .done _ ⟨.inl ⟨W.stop.1, ?_⟩, W.reach⟩, trivial⟩
  rw [W.regs (.rdi, .lit v) (List.mem_singleton_self _)]
  exact hv

/-- **A call of `malloc`**: its block, aligned for words, or the piece ends. -/
theorem AtCall.mallocA {A : MachineState → Prop} (L : Lib c S) (hp : Placed openCode k) (he : OEntry c) (h0 : Reaches s st) (H : AtCall k c lines bl sp' pf' pv σc "malloc" (i + 1) st) {n : Nat} (hn : (reg st.data .rdi).toNat = n)
    (hpos : 0 < n) (hi : (i, some "malloc@GOTPCREL") ∈ callsIn openCode 0 openCode.length) {jt : List (Nat × Nat)} {cuts : List Nat} {e v : Nat} (hv : (BitVec.ofNat 64 v) ≠ 0)
    (hw : ∃ lv, run openCode jt cuts (i + 1) (vS [] [] [(.rsp, .ptr 0 16), (.rax, .lit 0)] []) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toErr e v].any (·.ok lf)) = true)
    (cont : ∀ st' σ', AtL k c lines ((reg st'.data .rax, n) :: bl) sp' pf' pv σ' (i + 1) st' → reg st'.data .rax ≠ 0 → (8 ≤ n → (reg st'.data .rax).toNat % 8 = 0) → Kp c σc [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σ' st st' →
      (∀ q, InRange (reg st'.data .rax) n q → Born σc st.data.dmem q) → BlSame bl st.data.dmem st'.data.dmem → Reaches s st' → Eventually (step1 Host.exe) (OutL k s A) st') : Eventually (step1 Host.exe) (OutL k s A) st := by
  refine withReach (P := fun st' ↦ ∃ σ', st'.pc = retOf st.data ∧ (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧ LSt c.dc 16 (Keep c σc st.data.dmem) [(0, 16)] st.data σ' st'.data ∧
      ((reg st'.data .rax = 0 ∧ ORun c lines bl sp' pf' pv σ' st'.data) ∨
        (Got c lines bl sp' pf' pv σc st.data.dmem (reg st'.data .rax) n σ' st'.data ∧ (8 ≤ n → (reg st'.data .rax).toNat % 8 = 0))))
    (fun R hR ↦ H.run.malloc L.malloc L.fits he H.rsp H.df H.pc hn hpos fun st' σ' h1 h2 h3 h4 ↦ hR st' ⟨σ', h1, h2, h3, h4⟩) fun st' ⟨σ', h1, h2, h3, h4⟩ hre ↦ ?_
  have h3' : LSt c.dc 16 (KeepBut c σc st.data.dmem (fun _ ↦ False) fun _ ↦ False) [(0, 16)] st.data σ' st'.data := h3.sub fun q hq ↦ hq.1
  rcases h4 with ⟨h4, hR⟩ | ⟨⟨hne, hR, hb⟩, hal⟩
  · refine ((H.back he h1 h3' (fun q hq ↦ hq.elim False.elim False.elim) hR).refused hp he h4 hv hw).mono fun st2 ⟨g1, g2⟩ ↦ .inr ?_
    exact .inl (stop_lib (mem_libs hi rfl) h0 H.pc H.ret hre h1 (by rw [h3.rsp, H.rsp]; exact (add_add_ofNat c.l 8 8).symm) h4 g2 g1)
  · exact cont st' σ' (H.back he h1 h3' (fun q hq ↦ hq.elim False.elim False.elim) hR) hne hal ⟨h2, h3'⟩ hb ((⟨h2, h3'⟩ : Kp ..).bl he H.run (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, id⟩) (h0.trans hre)

/-- **A call of `malloc`**: its block, or the piece ends. -/
theorem AtCall.malloc {A : MachineState → Prop} (L : Lib c S) (hp : Placed openCode k) (he : OEntry c) (h0 : Reaches s st) (H : AtCall k c lines bl sp' pf' pv σc "malloc" (i + 1) st) {n : Nat} (hn : (reg st.data .rdi).toNat = n)
    (hpos : 0 < n) (hi : (i, some "malloc@GOTPCREL") ∈ callsIn openCode 0 openCode.length) {jt : List (Nat × Nat)} {cuts : List Nat} {e v : Nat} (hv : (BitVec.ofNat 64 v) ≠ 0)
    (hw : ∃ lv, run openCode jt cuts (i + 1) (vS [] [] [(.rsp, .ptr 0 16), (.rax, .lit 0)] []) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toErr e v].any (·.ok lf)) = true)
    (cont : ∀ st' σ', AtL k c lines ((reg st'.data .rax, n) :: bl) sp' pf' pv σ' (i + 1) st' → reg st'.data .rax ≠ 0 → Kp c σc [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σ' st st' →
      (∀ q, InRange (reg st'.data .rax) n q → Born σc st.data.dmem q) → BlSame bl st.data.dmem st'.data.dmem → Reaches s st' → Eventually (step1 Host.exe) (OutL k s A) st') : Eventually (step1 Host.exe) (OutL k s A) st :=
  H.mallocA L hp he h0 hn hpos hi hv hw fun st' σ' a b _ ↦ cont st' σ' a b

/-- **A call of `calloc`**: its block, all zero, or the piece ends. -/
theorem AtCall.calloc {A : MachineState → Prop} (L : Lib c S) (hp : Placed openCode k) (he : OEntry c) (h0 : Reaches s st) (H : AtCall k c lines bl sp' pf' pv σc "calloc" (i + 1) st) {n : Nat}
    (hn : (reg st.data .rdi).toNat * (reg st.data .rsi).toNat = n) (hpos : 0 < n) (hi : (i, some "calloc@GOTPCREL") ∈ callsIn openCode 0 openCode.length) {jt : List (Nat × Nat)} {cuts : List Nat} {e v : Nat}
    (hv : (BitVec.ofNat 64 v) ≠ 0)
    (hw : ∃ lv, run openCode jt cuts (i + 1) (vS [] [] [(.rsp, .ptr 0 16), (.rax, .lit 0)] []) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toErr e v].any (·.ok lf)) = true)
    (cont : ∀ st' σ', AtL k c lines ((reg st'.data .rax, n) :: bl) sp' pf' pv σ' (i + 1) st' → reg st'.data .rax ≠ 0 → Kp c σc [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σ' st st' →
      BytesAt st'.data.dmem (reg st'.data .rax) (List.replicate n 0) → BlSame bl st.data.dmem st'.data.dmem → Reaches s st' → Eventually (step1 Host.exe) (OutL k s A) st') : Eventually (step1 Host.exe) (OutL k s A) st := by
  refine withReach (P := fun st' ↦ ∃ σ', st'.pc = retOf st.data ∧ (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧ LSt c.dc 16 (Keep c σc st.data.dmem) [(0, 16)] st.data σ' st'.data ∧
      ((reg st'.data .rax = 0 ∧ ORun c lines bl sp' pf' pv σ' st'.data) ∨ (Got c lines bl sp' pf' pv σc st.data.dmem (reg st'.data .rax) n σ' st'.data ∧ BytesAt st'.data.dmem (reg st'.data .rax) (List.replicate n 0))))
    (fun R hR ↦ H.run.calloc L.calloc L.fits he H.rsp H.df H.pc hn hpos fun st' σ' h1 h2 h3 h4 ↦ hR st' ⟨σ', h1, h2, h3, h4⟩) fun st' ⟨σ', h1, h2, h3, h4⟩ hre ↦ ?_
  have h3' : LSt c.dc 16 (KeepBut c σc st.data.dmem (fun _ ↦ False) fun _ ↦ False) [(0, 16)] st.data σ' st'.data := h3.sub fun q hq ↦ hq.1
  rcases h4 with ⟨h4, hR⟩ | ⟨⟨hne, hR, -⟩, hb⟩
  · refine ((H.back he h1 h3' (fun q hq ↦ hq.elim False.elim False.elim) hR).refused hp he h4 hv hw).mono fun st2 ⟨g1, g2⟩ ↦ .inr ?_
    exact .inl (stop_lib (mem_libs hi rfl) h0 H.pc H.ret hre h1 (by rw [h3.rsp, H.rsp]; exact (add_add_ofNat c.l 8 8).symm) h4 g2 g1)
  · exact cont st' σ' (H.back he h1 h3' (fun q hq ↦ hq.elim False.elim False.elim) hR) hne ⟨h2, h3'⟩ hb ((⟨h2, h3'⟩ : Kp ..).bl he H.run (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, id⟩) (h0.trans hre)

/-- **A call of `free`** on the block `b` of the run. -/
theorem AtCall.free {R : MachineState → Prop} (L : Lib c S) (he : OEntry c) (h0 : Reaches s st) (H : AtCall k c lines bl sp' pf' pv σc "free" j st) {b : Region} (hdi : reg st.data .rdi = b.1) (hb : b ∈ bl) {bl' : List Region}
    (hsub : bl'.Sublist bl) (hnb : b ∉ bl')
    (cont : ∀ st' σ', AtL k c lines bl' sp' pf' pv σ' j st' → Kp c σc [(0, 16)] (InRange b.1 b.2) (fun _ ↦ False) σ' st st' → BlSame bl' st.data.dmem st'.data.dmem → Reaches s st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  refine withReach (P := fun st' ↦ ∃ σ', AtL k c lines bl' sp' pf' pv σ' j st' ∧ Kp c σc [(0, 16)] (InRange b.1 b.2) (fun _ ↦ False) σ' st st')
    (fun R hR ↦ H.run.free L.free L.fits he H.rsp H.df H.pc hdi hb hsub hnb fun st' σ' h1 h2 h3 h4 ↦ hR st' ⟨σ', H.back he h1 h4 (fun q hq ↦ hq.elim (fun hq ↦ (H.run.block_off he hb hq).1) False.elim) h3, h2, h4⟩)
    fun st' ⟨σ', h1, h2⟩ hre ↦ cont st' σ' h1 h2 (h2.bl he H.run (fun b' hb' ↦ hsub.subset hb') fun b' hb' q hq ↦ ⟨fun hq' ↦ live_disj H.run.frame.2.2.1 (H.run.blocks b' (hsub.subset hb')).1
      (H.run.blocks b hb).1 (fun e ↦ hnb (e ▸ hb')) hq hq', id⟩) (h0.trans hre)

/-- **A call of `eq_table`** on the slice `xs` at `a`, the `Vec` at the frame's offset `o`: its table, or the piece ends. -/
theorem AtCall.eqTable {A : MachineState → Prop} {Sc : Nat} (heq : EqTableAbort c.rt Sc c.X) (hSc : 160 ≤ Sc) (he : OEntry c) (h0 : Reaches s st) (H : AtCall k c lines bl sp' pf' pv σc Field.MultilinearEqTable.entryLabel j st)
    (hi : (i, some Field.MultilinearEqTable.entryLabel) ∈ callsIn openCode 0 openCode.length) {xs : List E} (hlen : xs.length < 59) (hS : Fits c (frameSize + stackFor xs.length Sc)) {o : Nat}
    (hdi : reg st.data .rdi = c.l + BitVec.ofNat 64 o) (ho : 16 ≤ o) (ho' : o + 24 ≤ 840) {a : BitVec 64} (hsi : reg st.data .rsi = a) (hdx : reg st.data .rdx = BitVec.ofNat 64 xs.length)
    (hA : Area (frameSize + stackFor xs.length Sc) σc c.X lines st.data a (24 * xs.length)) (hap : Apart (c.l + BitVec.ofNat 64 o) 24 a (24 * xs.length) ∨ xs.length = 0) (hat : EsAt st.data.dmem a xs)
    (cont : ∀ st' σ' lines' buf, AtL k c lines' ((buf, 24 * 2 ^ xs.length) :: bl) sp' pf' pv σ' j st' → Kp c σc [(0, 16), (o, o + 24)] (LineB c lines) (fun q ↦ c.X.W lines st.data.dmem q ∨ False) σ' st st' →
      WordAt st'.data.dmem (c.l + BitVec.ofNat 64 o) 8 (2 ^ xs.length) → WordAt st'.data.dmem (c.l + BitVec.ofNat 64 (o + 8)) 8 buf.toNat → WordAt st'.data.dmem (c.l + BitVec.ofNat 64 (o + 16)) 8 (2 ^ xs.length) →
      EsF st'.data.dmem buf (2 ^ xs.length) (ProverAsm.Mle.eqWeight xs) → buf.toNat % 8 = 0 → BlSame bl st.data.dmem st'.data.dmem → Reaches s st' → Eventually (step1 Host.exe) (OutL k s A) st') :
    Eventually (step1 Host.exe) (OutL k s A) st :=
  H.run.eqTable heq hSc he H.rsp H.df H.pc hlen hS hdi ho ho' hsi hdx hA hap hat
    (fun st' h1 h2 ↦ .inr (.inl (stop_sub (mem_subs hi (by decide +kernel)) h0 H.pc h2 h1)))
    fun st' σ' lines' buf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ↦ by
      have hsh : ∀ q, LineB c lines q ∨ (c.X.W lines st.data.dmem q ∨ False) → c.X.Shared lines st.data.dmem q := fun q hq ↦ hq.elim (fun hq ↦ .inl (.inr (.inr hq))) fun hq ↦ .inl (hq.resolve_right id)
      have K : Kp c σc [(0, 16), (o, o + 24)] (LineB c lines) (fun q ↦ c.X.W lines st.data.dmem q ∨ False) σ' st st' := ⟨h2, h4⟩
      exact cont st' σ' lines' buf (H.back he h1 h4 (fun q hq hs ↦ H.run.stackX q (.inl hs) (hsh q hq)) h3) K h5 h6 h7 h8 h9
        (K.bl he H.run (fun _ h ↦ h) fun b hb q hq ↦ ⟨fun h ↦ (H.run.blOff b hb q hq).1 (hsh q (.inl h)), fun h ↦ (H.run.blOff b hb q hq).1 (hsh q (.inr h))⟩) (h0.trans h10)

/-- **A call of `memcpy`** of `n` bytes from `a` to `p`, in the frame's ranges `dr` or in the call's own bytes. -/
theorem AtCall.memcpy {R : MachineState → Prop} (L : Lib c S) (he : OEntry c) (h0 : Reaches s st) (H : AtCall k c lines bl sp' pf' pv σc "memcpy" j st) {p a : BitVec 64} {n : Nat} (hdi : reg st.data .rdi = p) (hsi : reg st.data .rsi = a)
    (hn : (reg st.data .rdx).toNat = n) (hpos : 0 < n) (hnw : NoWrap p n) (hsM : Mapped st.data.dmem a n) (hsN : NoWrap a n) (hds : Apart p n a n) {dr : List (Nat × Nat)} (hd : ∀ q, InRange p n q → Dst c bl dr q)
    (hlow : (0, 16) ∈ dr)
    (cont : ∀ st', AtL k c lines bl sp' pf' pv σc j st' → Kp c σc dr (fun _ ↦ False) (InRange p n) σc st st' → BytesAt st'.data.dmem p (bytesOf st.data.dmem a n) → Reaches s st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hoff : ∀ q, InRange p n q → ¬scratchRet c.m0 c.N q ∨ InRange c.l 840 q := fun q hq ↦ by
    rcases hd q hq with ⟨_, _, j, hj, _, _, _, rfl⟩ | hq
    · exact .inr (inRange_of_lt _ hj)
    · exact .inl (ours_stk he H.run hq)
  refine withReach (P := fun st' ↦ AtL k c lines bl sp' pf' pv σc j st' ∧ Kp c σc dr (fun _ ↦ False) (InRange p n) σc st st' ∧ BytesAt st'.data.dmem p (bytesOf st.data.dmem a n))
    (fun R hR ↦ H.run.memcpy L.memcpy L.fits he H.rsp H.df H.pc hdi hsi hn hpos hnw hsM hsN hds hd hlow fun st' h1 h2 h3 h4 h5 ↦ hR st' ⟨⟨⟨h4.rsp, h4.df, ?_, h3⟩, h1.trans H.ret⟩, ⟨h2, h4⟩, h5⟩)
    fun st' ⟨h1, h2, h3⟩ hre ↦ cont st' h1 h2 h3 (h0.trans hre)
  exact saved_keep' he H.run H.saved h4 fun q hq ↦ hq.elim False.elim (hoff q)

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.AtCall.malloc
#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.AtCall.calloc
#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.AtCall.free
#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.AtCall.memcpy
