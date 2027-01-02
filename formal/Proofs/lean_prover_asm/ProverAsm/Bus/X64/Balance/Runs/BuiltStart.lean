module

public import ProverAsm.Bus.X64.Balance.Runs.BuiltTmpl
public import ProverAsm.Bus.X64.Balance.Runs.BuiltCalls
public import ProverAsm.Bus.X64.Balance.Runs.AtDrawn
import ProverAsm.Bus.X64.Balance.Runs.Levels
import ProverAsm.Bus.X64.Balance.Runs.FilKit
import ProverAsm.Bus.X64.Balance.Build.Values
import ProverAsm.Bus.X64.Balance.Kept
import ProverAsm.Bus.X64.Kit
import ProverAsm.Whir.X64.PcsOpen.ClaimsLoop
import ProverAsm.Heavy

/-!
# The sides' array in `leaf::prove_balance` (directives 776 to 855)

- `walkC`: a walk from a template with regions that it only reads and with known vector registers. `Body.argW`: a stack argument as a word of the frame.
- `Rows`: the array of the three sides, which the frame has at `1680` and at `1888`. `Arr`: the state at 855. `arr_step`: from the drawn challenges to it, or a refused allocation.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows
open ProverAsm.Bus.X64.Balance.Decompose (push pull sideBlks sideLay sideBeta)
open ProverAsm.Whir.Rec.Kit
open LeanVM.Parameters (E)
open LeanVM.Protocol.Compile (Sponge)
open ProverAsm.Model.Bus.Stages

@[expose] public section

/-- **The array of the three sides** at `o`, 64 bytes each: the blocks, the layout's address, the weights, `β`. -/
def Rows (c : Call) (F : Fix) (beta : E) (o : Nat) (m : MachineData) : Prop :=
  ∀ l < 3, FW c m (o + 64 * l) (sidePtr c l).toNat ∧ FW c m (o + 8 + 64 * l) (sideBlks c.a l).length ∧ FW c m (o + 16 + 64 * l) (bf c.m0 (1296 + 32 * l)).toNat ∧ FW c m (o + 24 + 64 * l) (F.sideW l).toNat ∧
    FW c m (o + 32 + 64 * l) 16 ∧ BytesAt m.dmem (bf c.m0 (o + 40 + 64 * l)) (sideBeta beta l).toBytes

/-- **The sides' array is made, twice** (directive 855). RBX has the count side's weights, RCX the number of the columns. -/
structure Arr [Kraken.Labels] (c : Call) (F : Fix) (s : BusState) (sp : Sponge) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop where
  body : Body c σ' lines (c.a.ps.heap.blocks ++ F.blocks c.a) 0 m
  sent : Sent c c.a.ps.heap.proof sp [] σ' m
  drawn : transcriptRun (busAt c.a.L c.a.colsA 0) c.a.ps.sponge = some (s, sp, [])
  words0 : Words0 c F m
  wordsP : WordsP c m
  rows : Rows c F s.beta 1680 m
  rows' : Rows c F s.beta 1888 m
  mu : ∀ l < 3, FW c m (1320 + 32 * l) (sideLay c.a l).mu
  w : EsAt m.dmem F.w s.w ∧ s.w.length = 16
  cw : EsAt m.dmem F.cw (Decompose.sideW s.w 2)
  limit : FW c m 64 (2 ^ 59 - 1)
  r12 : reg m .r12 = F.w
  r13 : reg m .r13 = BitVec.ofNat 64 16
  rbx : reg m .rbx = F.cw
  rcx : (reg m .rcx).toNat = c.a.cols.length

end

public section

section
variable [Host] {k : Nat} {c : Call} {own rs : List (BitVec 64 × Nat)} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {s0 st : MachineState}

/-- **A walk over the frame, parts of held blocks and regions that it only reads**, with the labels `ls` and the known vector registers `vr`. -/
theorem walkC {i ret : Nat} {rsN : List (Nat × Nat)} {regs : List (Reg64 × Sym)} {words : List Write} {al : List (Sym × Nat × Int)} {os : List Nat} {ls : List (Label × Nat)} {vr : List (RegMm × List Sym)} {vs : List (BitVec 64)} (hE : AtEntry c)
    (hp : Placed balanceCode k) (hS : 2464 ≤ c.S) (hb : Body c σ' lines own 0 st.data) (hpc : st.pc = Host.addrOf (k + i)) (hP : ∀ r ∈ regsOf c.m0 vs rsN, PartOf own r ∨ ProverAsm.Whir.Open.Seen c.S c.m0 64 st.data.dmem r)
    (ha : (regsOf c.m0 vs rsN).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2)
    (hr : RegsAt ((conTmpl i rsN regs words ret al os ls vr).envAt k (pG c.m0 vs) st.data) st.data regs) (hw : WordsAt c (regsOf c.m0 vs rsN) ((conTmpl i rsN regs words ret al os ls vr).envAt k (pG c.m0 vs) st.data) st.data.dmem words)
    (hal : ∀ p ∈ al, p.1.eval ((conTmpl i rsN regs words ret al os ls vr).envAt k (pG c.m0 vs) st.data) = ((conTmpl i rsN regs words ret al os ls vr).envAt k (pG c.m0 vs) st.data).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hos : ∀ o ∈ os, o % 16 = 0 ∧ o < 2456) (hls : ∀ p ∈ ls, ((conTmpl i rsN regs words ret al os ls vr).envAt k (pG c.m0 vs) st.data).base p.2 = (Kraken.label! p.1).toBitVec)
    (hvr : ∀ p ∈ vr, VecOk ((conTmpl i rsN regs words ret al os ls vr).envAt k (pG c.m0 vs) st.data) p.2 (st.data.zmms.get512 p.1)) :
    Walk k c own σ' lines (regsOf c.m0 vs rsN) (conTmpl i rsN regs words ret al os ls vr) (pG c.m0 vs) st where
  entry := hE
  placed := hp
  stack := hS
  body := hb
  pc := hpc
  regions := rfl
  parts r h := (hP r h).imp_right .inr
  apart := ha
  regs := ⟨_, rfl, hr⟩
  words := hw
  aliases := hal
  labels := hls
  bounds := ⟨os, rfl, hos⟩
  vregs := hvr

/-- **A stack argument** as a word of the frame. -/
theorem Body.argW {δ : Nat} {m : MachineData} (hE : AtEntry c) (h : Body c σ' lines own δ m) {i : Nat} (h1 : 1 ≤ i) (h8 : i ≤ 8) : FW c m (2456 + 8 * i) (stackArg c.m0 i) := by
  have e : ∀ j, bf c.m0 (2456 + 8 * i) + BitVec.ofNat 64 j = off (off (rspOf c.m0) 8) (8 * (i - 1) + j) := fun j ↦ by
    rw [show 2456 + 8 * i = 2456 + (8 + 8 * (i - 1)) by omega]
    simp only [bf, off, BitVec.ofNat_add]
    generalize BitVec.ofNat 64 (8 * (i - 1)) = y
    generalize BitVec.ofNat 64 j = z
    generalize rspOf c.m0 = x
    bv_omega
  have e0 : bf c.m0 (2456 + 8 * i) = off (rspOf c.m0) (8 * i) := by
    simp only [bf, off, BitVec.ofNat_add]
    generalize BitVec.ofNat 64 (8 * i) = y
    generalize rspOf c.m0 = x
    bv_omega
  refine Eqs.wordAt (d := c.m0.dmem) (n := 8) (fun j hj ↦ by rw [e]; exact h.arg hE (by omega)) ⟨fun j hj ↦ by rw [e]; exact hE.args.map _ (by omega), ?_⟩
  rw [e0]
  rfl

omit [Host] in
/-- The calls of `malloc`. -/
theorem built_mallocs : (778, some "malloc@GOTPCREL") ∈ callsIn balanceCode 0 balanceCode.length ∧ (870, some "malloc@GOTPCREL") ∈ callsIn balanceCode 0 balanceCode.length ∧ (1093, some "malloc@GOTPCREL") ∈ callsIn balanceCode 0 balanceCode.length := by decide +kernel

/-- The words of the count side's weights. -/
theorem cw_es {m : MachineData} {p : BitVec 64} {w : List E} (hw : NoWrap p 384) (h : ∀ q < 48, WordAt m.dmem (off p (8 * q)) 8 (if q = 0 then 1 else 0)) : EsAt m.dmem p (Decompose.sideW w 2) := by
  have hl : (Decompose.sideW w 2).length = 16 := by
    show ProverAsm.Model.Bus.Balance.countWeights.length = 16
    decide +kernel
  refine ⟨by rw [hl]; exact hw, eBytes_flat _ _ fun j hj ↦ ?_⟩
  rw [hl] at hj
  have := Steps.bytesAt_of_limbsAt (Steps.limbsAt_count j hj) (d := m.dmem) (p := off p (24 * j)) fun t ht u hu ↦ by
    have := h (3 * j + t) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    refine known_word ?_ hu
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * j + 8 * t = 8 * (3 * j + t) by omega]
    have e : (BitVec.ofNat 64 (if 3 * j + t = 0 then 1 else 0)).toNat = if 3 * j + t = 0 then 1 else 0 := by split <;> rfl
    rw [e]
    exact this
  rwa [List.getD_eq_getElem _ _ (by show _ < (Decompose.sideW w 2).length; rw [hl]; exact hj)] at this

omit [Host] in
theorem one_mem : (Statement.Bus.oneLabel, wordsLE [1, 0, 0]) ∈ balanceRodata := by decide

omit [Host] in
theorem regs_kept {l : List Reg64} {m m1 m2 : MachineData} (hl : l.all calleeSaved = true) (h1 : ∀ r ∈ l, reg m1 r = reg m r) (h2 : ∀ r, calleeSaved r = true → reg m2 r = reg m1 r) : ∀ r ∈ l, reg m2 r = reg m r :=
  fun r hr ↦ (h2 r (List.all_eq_true.mp hl r hr)).trans (h1 r hr)

omit [Host] in
/-- The values that the leaf of `bdC` gives a row's words. -/
theorem bdC_row (F : Fix) (cw : BitVec 64) {beta : E} {m : MachineData} {ev : Nat → BitVec 64} (o : Nat) (h : ∀ j < 24, WordAt m.dmem (bf c.m0 (o + 8 * j)) 8 (ev j).toNat)
    (v0 : ∀ l < 3, ev (8 * l) = sidePtr c l ∧ (ev (8 * l + 1)).toNat = (sideBlks c.a l).length ∧ ev (8 * l + 2) = bf c.m0 (1296 + 32 * l) ∧ ev (8 * l + 3) = ({ F with cw := cw } : Fix).sideW l ∧ (ev (8 * l + 4)).toNat = 16)
    (vb : ∀ l < 3, ∀ p, (∀ t < 3, WordAt m.dmem (off p (8 * t)) 8 (ev (8 * l + 5 + t)).toNat) → BytesAt m.dmem p (sideBeta beta l).toBytes) : Rows c { F with cw := cw } beta o m := fun l hl ↦ by
  obtain ⟨e0, e1, e2, e3, e4⟩ := v0 l hl
  have g : ∀ j < 8, WordAt m.dmem (bf c.m0 (o + 64 * l + 8 * j)) 8 (ev (8 * l + j)).toNat := fun j hj ↦ by
    have := h (8 * l + j) (by omega)
    rwa [show o + 8 * (8 * l + j) = o + 64 * l + 8 * j by omega] at this
  refine ⟨?_, ?_, ?_, ?_, ?_, vb l hl _ fun t ht ↦ ?_⟩
  · have := g 0 (by decide); simp only [Nat.mul_zero, Nat.add_zero, e0] at this; exact this
  · have := g 1 (by decide); rw [e1, show o + 64 * l + 8 * 1 = o + 8 + 64 * l by omega] at this; exact this
  · have := g 2 (by decide); rw [e2, show o + 64 * l + 8 * 2 = o + 16 + 64 * l by omega] at this; exact this
  · have := g 3 (by decide); rw [e3, show o + 64 * l + 8 * 3 = o + 24 + 64 * l by omega] at this; exact this
  · have := g 4 (by decide); rw [e4, show o + 64 * l + 8 * 4 = o + 32 + 64 * l by omega] at this; exact this
  · have := g (5 + t) (by omega)
    rw [show o + 64 * l + 8 * (5 + t) = o + 40 + 64 * l + 8 * t by omega, ← bf_off, show 8 * l + (5 + t) = 8 * l + 5 + t by omega] at this
    exact this

omit [Host] in
/-- The same word, its value written otherwise. -/
theorem _root_.ProverAsm.Runtime.WordAt.trans_eq {d : DataMem} {a : BitVec 64} {n v v' : Nat} (h : WordAt d a n v) (e : v = v') : WordAt d a n v' := e ▸ h

variable {F : Fix} {s : BusState} {sp : Sponge} {R : MachineState → Prop} {Sr : Nat}

set_option maxHeartbeats 2000000 in
/-- **From the drawn challenges to the sides' array** (directives 776 to 855), or a refused allocation. -/
theorem arr_step (hj : ∃ calls, leafJobAllocs calls) (hmal : MallocSpec c.rt Sr) (hE : AtEntry c) (hp : Placed balanceCode k) (hS : Sr + 2464 ≤ c.S) (hA : AtDrawn c F s sp σ' lines st.data) (hpc : st.pc = Host.addrOf (k + 776)) (hs : Reaches s0 st)
    (hR : ∀ st', BalanceRefused k s0 st' → R st')
    (cont : ∀ F' σ'' st2, st2.pc = Host.addrOf (k + 855) → Arr c F' s sp σ'' lines st2.data → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st := by
  have hS0 : 2464 ≤ c.S := by omega
  have W := walkG (l := "malloc") (by decide +kernel) (i := 776) (ret := 779) (rsN := []) (regs := []) (words := []) (al := []) (os := []) (vs := [gotAddr "malloc"]) hE hp hS0 hA.body hpc rfl (fun _ h ↦ absurd h List.not_mem_nil) .nil trivial trivial
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
  refine W.go bdA_walk hs fun lf st1 hlf hl1 hs1 ↦ ?_
  simp only [bdALf, Bool.and_eq_true] at hlf
  obtain ⟨p1, p2, b1, t1, r1⟩ := W.calls hl1 hlf.1 (by decide)
  refine b1.malloc (i := 778) (n := 384) hj hmal hE hS p1 p2 built_mallocs.1 (by rw [regIs_eval hl1 hlf.2]; simp only [Sym.eval]; rfl) (by decide) hs1 fun σ2 st2 q1 b2 t2 r2 s2 g2 ↦ ?_
  refine alloc_test (i := 779) bdB_walk hE hp hS0 b2 g2 q1 s2 hR fun st3 q3 nz al b3 t3 r3 a3 s3 ↦ ?_
  generalize hv : reg st2.data .rax = v at nz al b3 t3 a3
  have rk : ∀ r ∈ [Reg64.r12, .r13, .r14, .r15, .rbp], reg st3.data r = reg st.data r := fun r hr ↦ (r3 r hr).trans (regs_kept (by decide) r1 r2 r hr)
  have T : Stay c [] ((balancePs c.m0, 288) :: (c.a.ps.heap.blocks ++ F.blocks0 c.a)) st.data st3.data :=
    (Stay.more (Stay.more ⟨t1.fr.mono (by decide), t1.own⟩ t2 (fun _ h ↦ h) (by decide)) t3 (fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self) fun hb ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)) (by decide))
  have hl := ProverAsm.Whir.Open.own_live b3.call (b := (v, 384)) List.mem_cons_self
  have hnd := (List.nodup_cons.mp (ProverAsm.Whir.Open.own_nodup b3.call)).1
  have hw := fun b hb ↦ (ProverAsm.Whir.Open.own_live b3.call (b := b) hb).2.1
  obtain ⟨o1, o2⟩ := b3.con hE (by omega) one_mem (by decide)
  have o1 := o1.head (n := 16) (by decide) (show 16 ≤ (wordsLE [1, 0, 0]).length by decide)
  have ou := ProverAsm.Whir.X64.PcsOpen.us_of_bytes (ws := [1, 0, 0]) (by decide) o2.1
  have hP : PartOf ((v, 384) :: (c.a.ps.heap.blocks ++ F.blocks0 c.a)) (v, 384) := partOf_head List.mem_cons_self (by decide) (Nat.le_refl _)
  obtain ⟨-, i0, -, i1, -, i2, -, i3, -, -, -, -⟩ := hE.call.inputs.inputsAt
  let bw : Nat → BitVec 64 := fun t ↦ BitVec.ofNat 64 (wordOf st.data.dmem (bf c.m0 (1216 + 8 * t)) 8)
  have hbw : ∀ t < 3, WordAt st.data.dmem (bf c.m0 (1216 + 8 * t)) 8 (bw t).toNat := fun t ht ↦ wn (hA.body.word hE hS0 (by omega))
  have W3 := walkC (i := 781) (ret := 0) (rsN := [(18, 384), (19, 16)]) (vs := [v, addrOf Statement.Bus.oneLabel, F.w, reg c.m0 .rcx, reg st.data .rbp, reg c.m0 .rsi, BitVec.ofNat 64 (push c.a).length, bw 0, bw 1, bw 2, reg c.m0 .r9,
      BitVec.ofNat 64 (stackArg c.m0 1), BitVec.ofNat 64 (stackArg c.m0 3)]) (regs := bdC.regs.tail) (words := bdC.words) (al := []) (os := [1216]) (ls := [(Statement.Bus.oneLabel, 2)]) (vr := []) hE hp hS0 b3 q3
    (fun r hr ↦ by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact .inl hP
      · obtain rfl := List.mem_singleton.mp hr
        exact .inr o1.seen)
    (List.pairwise_pair.mpr (o1.apart hw hP).symm)
    ⟨a3.trans (BitVec.add_zero v).symm, rv (i := 20) ((rk .r12 (by simp)).trans hA.r12), rv (i := 21) ((rk .r15 (by simp)).trans hA.r15), rv (i := 22) (rk .rbp (by simp)), trivial⟩
    ⟨⟨rfl, by decide, (by decide : 2 ≤ 2), un (ou 0 (by decide))⟩, ⟨rfl, by decide, (by decide : 2 ≤ 2), un (ou 1 (by decide))⟩, ⟨rfl, by decide, Nat.zero_le _, wv (T.fw hA.wordsP.ptr (by decide) (by decide))⟩,
      ⟨rfl, by decide, Nat.zero_le _, wv (wn (T.fw hA.wordsP.len (by decide) (by decide)))⟩, ⟨rfl, by decide, Nat.zero_le _, wv (T.fw (hbw 0 (by decide)) (by decide) (by decide))⟩,
      ⟨rfl, by decide, Nat.zero_le _, wv (T.fw (hbw 1 (by decide)) (by decide) (by decide))⟩, ⟨rfl, by decide, Nat.zero_le _, wv (T.fw (hbw 2 (by decide)) (by decide) (by decide))⟩,
      ⟨rfl, by decide, Nat.zero_le _, wv (T.fw hA.count (by decide) (by decide))⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn (b3.argW hE (i := 1) (by decide) (by decide)))⟩,
      ⟨rfl, by decide, Nat.zero_le _, wv (wn (b3.argW hE (i := 3) (by decide) (by decide)))⟩, trivial⟩
    (fun _ h ↦ absurd h List.not_mem_nil) (by decide) (fun p hp ↦ by obtain rfl := List.mem_singleton.mp hp; rfl) (fun _ h ↦ absurd h List.not_mem_nil)
  refine W3.go bdC_walk s3 fun lf st4 hlf hl4 s4 ↦ ?_
  simp only [bdCLf, Bool.and_eq_true] at hlf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, e12⟩, e15⟩, ebp⟩, ebx⟩, ecx⟩, rA⟩, rB⟩, h1384⟩, c0⟩, cs⟩ := hlf
  simp only [atStill, Bool.and_eq_true] at h1
  obtain ⟨b4, t4, -, r4⟩ := W3.wrote (j := 0) (n := 384) (N := 384) (x := v) (p := v) (o := 0) hl4 h1.2 (by decide) rfl List.mem_cons_self (by decide) (BitVec.add_zero v).symm (Nat.le_refl _)
  have t4 := t4 (c.a.ps.heap.blocks ++ F.blocks0 c.a) fun b hb ↦ ⟨List.mem_cons_of_mem _ hb, fun e ↦ hnd (e ▸ hb)⟩
  have T4 : Stay c (frOf bdCLim) ((balancePs c.m0, 288) :: (c.a.ps.heap.blocks ++ F.blocks0 c.a)) st.data st4.data := ⟨(T.fr.trans t4.fr).mono (by decide), T.own.trans t4.own⟩
  have hb4 : Body c σ2 lines (c.a.ps.heap.blocks ++ ({ F with cw := v } : Fix).blocks c.a) 0 st4.data := b4.perm List.perm_middle
  have hF0 : ∀ b ∈ F.blocks0 c.a, b ∈ (balancePs c.m0, 288) :: (c.a.ps.heap.blocks ++ F.blocks0 c.a) := fun b hb ↦ List.mem_cons_of_mem _ (List.mem_append_right _ hb)
  have hFw : (F.w, 384) ∈ (balancePs c.m0, 288) :: (c.a.ps.heap.blocks ++ F.blocks0 c.a) := hF0 _ (by simp [Fix.blocks0])
  have rows : ∀ o, sidesAre o lf = true → Rows c { F with cw := v } s.beta o st4.data := fun o ho ↦ by
    have hj := fun j (hj : j < 24) ↦ W3.word (r := 0) (o := o + 8 * j + 8) hl4 (List.all_eq_true.mp ho j (List.mem_range.mpr hj)) (by omega) (Nat.zero_le _)
    refine bdC_row F v o hj (fun l hl ↦ ?_) fun l hl p hp ↦ ?_
    · obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
      · exact ⟨var_eval, word_nat hA.wordsP.len, W3.frP _, var_eval, rfl⟩
      · exact ⟨var_eval, (congrArg BitVec.toNat var_eval).trans hA.rbp, W3.frP _, var_eval, rfl⟩
      · exact ⟨var_eval, (congrArg BitVec.toNat var_eval).trans ((word_nat (b3.argW hE (i := 1) (by decide) (by decide))).trans i2), W3.frP _, W3.ptr0, rfl⟩
    · obtain hl | rfl : l < 2 ∨ l = 2 := by omega
      · rw [sideBeta, ite_eq_right (by omega)]
        refine (moved_words (a := bf c.m0 1216) (n := 24) fun t ht ↦ ⟨(bw t).toNat, ?_, ?_⟩).bytes (Nat.le_of_eq (NativeProver.Transcript.length_toBytes _)) hA.beta
        · rw [bf_off]; exact hbw t (by omega)
        · have := hp t (by omega)
          obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
          all_goals
            obtain rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 := by omega
            all_goals
              refine this.trans_eq ?_
              exact congrArg BitVec.toNat var_eval
      · rw [show sideBeta s.beta 2 = (0 : E) from rfl]
        refine Steps.bytesAt_of_limbsAt (g := fun _ ↦ 0#64) (v := 0) (by unfold ProverAsm.Transcript.X64Tier.LimbsAt; decide +kernel) fun t ht u hu ↦ ?_
        have := hp t ht
        rw [BitVec.ofNat_add, ← BitVec.add_assoc]
        refine known_word ?_ hu
        obtain rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 := by omega
        all_goals exact this
  refine cont { F with cw := v } σ2 st4 (at_pc hl4 (beq_iff_eq.mp h1.1)) {
    body := hb4
    sent := hA.sent.same (fun b hb ↦ hb4.call.own.live b (List.mem_append_left _ hb)) (T4.own.sub fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self) fun hb ↦ List.mem_cons_of_mem _ (List.mem_append_left _ hb))
    drawn := hA.drawn
    words0 := (⟨hA.words0.pub, hA.words0.sponge, hA.words0.out, hA.words0.offs, hA.words0.pubAt⟩ : Words0 c { F with cw := v } st.data).keep hE hA.body hb4 T4 (by decide) hF0
    wordsP := hA.wordsP.keep T4 (by decide)
    rows := rows _ rA
    rows' := rows _ rB
    mu := fun l hl ↦ ?_
    w := ⟨(T4.held (.inr ⟨_, hFw, rfl, by rw [hA.w.2]⟩)).es hA.w.1, hA.w.2⟩
    cw := cw_es hl.2.1 fun q hq ↦ ?_
    limit := T4.fw hA.limit (by decide) (by decide)
    r12 := (regIs_eval hl4 e12).trans var_eval
    r13 := ((r4 _ List.mem_cons_self).trans (rk .r13 (by simp))).trans (BitVec.eq_of_toNat_eq hA.r13)
    rbx := (regIs_eval hl4 ebx).trans (W3.ptr0 (i := 0))
    rcx := (congrArg BitVec.toNat ((regIs_eval hl4 ecx).trans var_eval)).trans ((word_nat (b3.argW hE (i := 3) (by decide) (by decide))).trans i3) } s4
  · obtain hl2 | rfl : l < 2 ∨ l = 2 := by omega
    · refine T4.fw (hA.mu l hl2) ?_ (by omega)
      obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
      all_goals decide
    · have h := W3.word (r := 0) (o := 1384 + 8) hl4 h1384 (by decide) (Nat.zero_le _)
      have e : (Sym.reg .r14).eval (bdC.envAt k (pG c.m0 [v]) st3.data) = reg st3.data .r14 := by simp only [Sym.eval]; rfl
      refine h.trans_eq ?_
      refine Eq.trans ?_ hA.r14
      rw [← rk .r14 (by simp)]
      simp only [Sym.eval]
      rfl
  · by_cases h0 : q = 0
    · subst h0
      exact W3.word (r := 1) (o := 0) hl4 c0 (by decide) (by decide : 1 ≤ 2)
    · have := W3.word (r := 1) (o := 8 * q) hl4 (v := .lit 0) (by
        have := List.all_eq_true.mp cs (q - 1) (List.mem_range.mpr (by omega))
        rwa [show 8 + 8 * (q - 1) = 8 * q by omega] at this) (by omega) (by decide : 1 ≤ 2)
      rw [ite_eq_right h0]
      exact this

#guard_axioms arr_step

end

end

end ProverAsm.Bus.X64.Balance.CutState
