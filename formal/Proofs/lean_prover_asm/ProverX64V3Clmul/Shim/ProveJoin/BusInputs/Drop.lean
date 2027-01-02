import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.Count
import ProverAsm.Heavy

/-!
# A table of the loop: its drop

`Loop.drop`: from 4200 the code frees what is left of table `t`: the names' buffers, the columns' and the padding's, and its `Flushes`; then it goes to the next table, or to 4221 after the last.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.Cut ProverX64V3Clmul.Shim.ProveJoin.BusTables ProverX64V3Clmul.Shim.ProveJoin.Rows
open ProverAsm.Bus.X64.BodyKit hiding FrSame After FrSame.trans FrSame.mono callee_step rt_step pure_step malloc_step free_step
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Bus.X64.LayoutTables (TableAt TableShape FlushesAt Buf)
open ProverAsm.Model.Layout.Verifier (tablesRs)

set_option linter.unusedSectionVars false
set_option maxRecDepth 4000

/-- The names' buffers from the name `i` on, and the table's other blocks. -/
abbrev namesB (s : TableShape) (i : Nat) : List (BitVec 64 × Nat) := (s.names.drop i).flatMap (·.block 1)

theorem namesB_cons {s : TableShape} {i : Nat} (h : i < s.names.length) : namesB s i = s.names[i].block 1 ++ namesB s (i + 1) := by
  unfold namesB
  rw [List.drop_eq_getElem_cons h, List.flatMap_cons]

theorem rows_full : ∀ t (h : t < tablesRs.length), ∀ r ∈ tablesRs[t].flushes.push ++ tablesRs[t].flushes.pull, r.length ≠ 0 := by decide +kernel

theorem usize_of {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) : UsizeAt d a v := ProverAsm.Bus.X64.LayoutTables.Extend.usizeAt_of_wordAt h (word_lt h)

/-- The words of the frame in the drop of table `t`. -/
abbrev dropWs (tp : BitVec 64) (tc t : Nat) (s : TableShape) : List (Nat × Nat) :=
  (336, aC (t + 1)) :: ([(144, aB (t + 1)), (192, rowV t s 1), (1728, aB (t + 1)), (1280, aB (t + 1)), (504, rowV t s 3), (512, rowV t s 4), (112, (tp + BitVec.ofNat 64 (104 * (t + 1))).toNat), (160, rowV t s 0)] ++ loopW tp tc)

section
variable [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks W : List (BitVec 64 × Nat)) (m0 : MachineData) (lines' : Nat → BitVec 64 × Nat)
  (own0 : List (BitVec 64 × Nat)) (d0 : DataMem) (s0 : MachineState)

/-- **Table `t` while it is dropped**: the blocks `Bs` of it are left, and its names from `i` on have their headers; the loop's state is that of the next table. -/
structure Dr (vP vQ vC : VecHdr) (tp : BitVec 64) (tc : Nat) (ss : List TableShape) {t : Nat} (ht : t < ss.length) (hx : t < tablesRs.length) (f : Nat) (σ' : RtState) (own Bs : List (BitVec 64 × Nat)) (i : Nat) (ws : List (Nat × Nat)) (st : MachineState) : Prop where
  lp : Loop rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0 f σ' own vP vQ vC (aB (t + 1)) (aB (t + 1)) (aC (t + 1)) tp tc ss (t + 1) ws st
  now : Nw rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0 f (Bs ++ loopXs vP vQ vC tp tc ss (t + 1)) σ' own st
  hd : ∀ j (h : j < ss[t].names.length), i ≤ j → WordAt st.data.dmem (ss[t].columns.ptr + BitVec.ofNat 64 (24 * j)) 8 ss[t].names[j].cap ∧ WordAt st.data.dmem (ss[t].columns.ptr + BitVec.ofNat 64 (24 * j + 8)) 8 ss[t].names[j].ptr.toNat
  fl : FlushesAt st.data.dmem (fr m0 528) tablesRs[t].flushes ss[t].flushes

end

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own own'' own0 Xs Ys : List (BitVec 64 × Nat)} {d0 : DataMem} {k tc t f f' : Nat} {s0 st st' : MachineState} {R : MachineState → Prop} {vP vQ vC : VecHdr} {tp : BitVec 64} {ss : List TableShape} {ws ws' : List (Nat × Nat)}

local notation "Lp" => Loop rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0
local notation "Now" => Nw rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0
local notation "Dp" => Dr (rt := rt) (S := S) (σ := σ) (T := T) (pool := pool) (wp := wp) (tb := tb) (cell := cell) (sc := sc) (blocks := blocks) (W := W) (m0 := m0) (lines' := lines') (own0 := own0) (d0 := d0) (s0 := s0) (t := t)


theorem Nw.tail {Bs : List (BitVec 64 × Nat)} (N : Now f (Bs ++ Xs) σ' own st) : Now f Xs σ' own st := by
  have h := N.nd
  rw [List.append_assoc] at h
  exact ⟨N.kept, (List.nodup_append.mp h).2.1, fun b hb ↦ N.mem b (by rw [List.append_assoc]; exact List.mem_append_right _ hb), N.frame, N.blocks, N.reach⟩

/-- The table's drop after code that wrote the ranges `L` of the frame, and no byte of a block that is left. -/
theorem Dr.keep {ht : t < ss.length} {hx : t < tablesRs.length} {Bs Bs' : List (BitVec 64 × Nat)} {i i' : Nat} {L : List (Nat × Nat)} (h : Dp vP vQ vC tp tc ss ht hx f σ' own Bs i ws st) (N : Now f' (Bs' ++ loopXs vP vQ vC tp tc ss (t + 1)) σ'' own'' st')
    (hf : FrSame m0 L st.data.dmem st'.data.dmem) (hs : OwnSame ((Bs' ++ loopXs vP vQ vC tp tc ss (t + 1)) ++ own0) st.data.dmem st'.data.dmem) (hw : ∀ p ∈ ws', p ∈ ws) (hc : ((hdrs ++ ws'.map (·.1)).all fun o ↦ clear L o 8 && Nat.ble (o + 8) 2888) = true)
    (hl : clear L 528 48 = true) (hi : i ≤ i') (hn : i' < ss[t].names.length → (ss[t].columns.ptr, 24 * ss[t].columns.cap) ∈ Bs' ∧ ss[t].names.length ≤ ss[t].columns.cap) (hb : ∀ b ∈ ss[t].flushes.blocks, b ∈ Bs') :
    Dp vP vQ vC tp tc ss ht hx f' σ'' own'' Bs' i' ws' st' := by
  have hs1 : OwnSame Bs' st.data.dmem st'.data.dmem := fun b hb ↦ hs b (List.mem_append_left _ (List.mem_append_left _ hb))
  refine ⟨h.lp.keep N.tail hf (fun b hb ↦ hs b (by rw [List.append_assoc]; exact List.mem_append_right _ hb)) hw hc, N, fun j hj hij ↦ ?_, h.fl.move (fun q hq ↦ hf.byte hl (by omega) hq) fun q ⟨b, hb', hq⟩ ↦ hs1 b (hb b hb') q hq⟩
  obtain ⟨m, hcap⟩ := hn (by omega)
  obtain ⟨w1, w2⟩ := h.hd j hj (by omega)
  exact ⟨word_block (b := (ss[t].columns.ptr, 24 * ss[t].columns.cap)) (hs1 _ m) (by simp only; omega) w1, word_block (b := (ss[t].columns.ptr, 24 * ss[t].columns.cap)) (hs1 _ m) (by simp only; omega) w2⟩

variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

/-- A walk of the drop that writes nothing, or the frame alone. -/
theorem Dr.walk {ht : t < ss.length} {hx : t < tablesRs.length} {Bs : List (BitVec 64 × Nat)} {i i' : Nat} (L : List (Nat × Nat)) (h : Dp vP vQ vC tp tc ss ht hx 2936 σ' own Bs i ws st) {rs : List (BitVec 64 × Nat)} {E : Env} {e : Exp} (G : Got S m0 rs E k e st.data.dmem s0 st')
    (hk : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines' own st'.data) (hl : (e.lim.all fun p ↦ Nat.beq p.1 0) = true) (hr : inRun (frOf e.lim) = true) (hL : FrSame m0 L st.data.dmem st'.data.dmem) (hw : ∀ p ∈ ws', p ∈ ws)
    (hc : ((hdrs ++ ws'.map (·.1)).all fun o ↦ clear L o 8 && Nat.ble (o + 8) 2888) = true) (hl' : clear L 528 48 = true) (hi : i ≤ i')
    (hn : i' < ss[t].names.length → (ss[t].columns.ptr, 24 * ss[t].columns.cap) ∈ Bs ∧ ss[t].names.length ≤ ss[t].columns.cap) (hb : ∀ b ∈ ss[t].flushes.blocks, b ∈ Bs) : Dp vP vQ vC tp tc ss ht hx f σ' own Bs i' ws' st' := by
  obtain ⟨N1, o1⟩ := h.now.walk H G hk hl hr
  exact h.keep N1 hL o1 hw hc hl' hi hn hb

/-- `free` of one of the table's blocks. -/
theorem Dr.free {ht : t < ss.length} {hx : t < tablesRs.length} {Bs Bs' : List (BitVec 64 × Nat)} {i i' : Nat} (hfree : FreeSpec rt Sr) (hSr : Sr + 2888 + 112 ≤ S) (h : Dp vP vQ vC tp tc ss ht hx 2944 σ' own Bs i ws st) (hpc : st.pc = Kraken.label! "free") {b : BitVec 64 × Nat}
    (hp : Bs.Perm (b :: Bs')) (hdi : reg st.data .rdi = b.1) (hc : ((hdrs ++ ws.map (·.1)).all fun o ↦ clear [] o 8 && Nat.ble (o + 8) 2888) = true) (hi : i ≤ i')
    (hn : i' < ss[t].names.length → (ss[t].columns.ptr, 24 * ss[t].columns.cap) ∈ Bs' ∧ ss[t].names.length ≤ ss[t].columns.cap) (hb : ∀ b ∈ ss[t].flushes.blocks, b ∈ Bs')
    (cont : ∀ st' σ'' own'', Dp vP vQ vC tp tc ss ht hx 2936 σ'' own'' Bs' i' ws st' → After m0 rw s0 st "free" [] (own.filter (· ∉ [b])) st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st :=
  h.now.free H hfree hSr hpc (hp.append_right _) hdi fun st' σ'' own'' N A o ↦ cont st' σ'' own'' (h.keep N A.frame o (fun _ h ↦ h) hc rfl hi hn hb) A

/-- **The code at the name `i`** of the table that it drops, at directive 4211. -/
structure AtDrop (vP vQ vC : VecHdr) (tp : BitVec 64) (tc : Nat) (ss : List TableShape) (ht : t < ss.length) (hx : t < tablesRs.length) (σ' : RtState) (own : List (BitVec 64 × Nat)) (i : Nat) (st : MachineState) : Prop where
  dr : Dp vP vQ vC tp tc ss ht hx 2936 σ' own (namesB ss[t] i ++ (ss[t].columns.block 24 ++ (ss[t].padding.block 24 ++ ss[t].flushes.blocks))) i (dropWs tp tc t ss[t]) st
  r14 : reg st.data .r14 = (Kraken.label! "free").toBitVec
  r13 : reg st.data .r13 = vP.ptr
  rbp : reg st.data .rbp = BitVec.ofNat 64 (aB (t + 1))
  r12 : reg st.data .r12 = tp
  r15 : reg st.data .r15 = BitVec.ofNat 64 (nS t - i)
  rbx : reg st.data .rbx = ss[t].columns.ptr + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 8
  cap : ss[t].names.length = nS t ∧ nS t ≤ ss[t].columns.cap

end


section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own own'' own0 Xs Ys : List (BitVec 64 × Nat)} {d0 : DataMem} {k tc t f f' : Nat} {s0 st st' : MachineState} {R : MachineState → Prop} {vP vQ vC : VecHdr} {tp : BitVec 64} {ss : List TableShape} {ws ws' : List (Nat × Nat)}

local notation "Lp" => Loop rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0
local notation "Now" => Nw rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0
local notation "Dp" => Dr (rt := rt) (S := S) (σ := σ) (T := T) (pool := pool) (wp := wp) (tb := tb) (cell := cell) (sc := sc) (blocks := blocks) (W := W) (m0 := m0) (lines' := lines') (own0 := own0) (d0 := d0) (s0 := s0) (t := t)

local notation "AtD" => AtDrop (rt := rt) (S := S) (σ := σ) (T := T) (pool := pool) (wp := wp) (tb := tb) (cell := cell) (sc := sc) (blocks := blocks) (W := W) (m0 := m0) (lines' := lines') (own0 := own0) (d0 := d0) (s0 := s0) (t := t)

/-- The state of the loop in the next table, and the blocks of this one. -/
theorem Loop.next {nP nQ nZ : Nat} (h : Lp f σ' own vP vQ vC nP nQ nZ tp tc ss t ws st) (ht : t < ss.length) :
    Lp f σ' own vP vQ vC nP nQ nZ tp tc ss (t + 1) ws st ∧ Now f ((namesB ss[t] 0 ++ (ss[t].columns.block 24 ++ (ss[t].padding.block 24 ++ ss[t].flushes.blocks))) ++ loopXs vP vQ vC tp tc ss (t + 1)) σ' own st := by
  have hp : ((namesB ss[t] 0 ++ (ss[t].columns.block 24 ++ (ss[t].padding.block 24 ++ ss[t].flushes.blocks))) ++ loopXs vP vQ vC tp tc ss (t + 1)).Perm (loopXs vP vQ vC tp tc ss t) := by
    rw [List.perm_iff_count]
    intro b
    simp only [loopXs, rest_cons ht, namesB, List.drop_zero, TableShape.blocks, List.count_append, List.count_cons]
    omega
  have N := h.now.perm hp
  exact ⟨⟨N.tail, h.six, h.P, h.Q, h.C, h.hP, h.hQ, h.hC, h.ws, fun i hi hi' hti ↦ h.tabs i hi hi' (by omega)⟩, N⟩

variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

set_option maxHeartbeats 600000 in
/-- **The start of a table's drop**: from 4200 to the first name. -/
theorem Loop.dropStart (hpl : Placed peCode k) (ht : t < 6) (ht' : t < ss.length) (hx : t < tablesRs.length) (h : Lp 2936 σ' own vP vQ vC (aB (t + 1)) (aB (t + 1)) (aC (t + 1)) tp tc ss t (midWs tp tc t ss[t]) st) (hpc : st.pc = Host.addrOf (k + 4200))
    (r14 : reg st.data .r14 = (Kraken.label! "free").toBitVec) (r13 : reg st.data .r13 = vP.ptr) (rbp : reg st.data .rbp = BitVec.ofNat 64 (aB (t + 1))) (r15 : reg st.data .r15 = BitVec.ofNat 64 (nS t)) (rsi : reg st.data .rsi = BitVec.ofNat 64 (aC (t + 1)))
    (cont : ∀ st', AtD vP vQ vC tp tc ss ht' hx σ' own 0 st' → st'.pc = Host.addrOf (k + 4211) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have N := h.now
  have hs := a_small (t + 1) (by omega)
  have w192 : WordAt st.data.dmem (fr m0 192) 8 ss[t].columns.ptr.toNat := h.ws (192, rowV t ss[t] 1) (by simp)
  have w96 : WordAt st.data.dmem (fr m0 96) 8 tp.toNat := h.ws (96, tp.toNat) (by simp)
  refine go H hpl N.kept (okDrop t ht) [0, 0, vP.ptr, BitVec.ofNat 64 (aB (t + 1)), tp, 0, ss[t].columns.ptr] 0 rfl rfl hpc (fun _ hr ↦ absurd hr List.not_mem_nil) List.Pairwise.nil (.inl rfl) N.reach ⟨r14, r13, rbp, r15, rsi, trivial⟩ ⟨w192, w96, trivial⟩ rfl trivial trivial trivial ⟨trivial, trivial⟩ rfl
    ⟨fun st1 G hk ↦ ?_, trivial⟩
  obtain ⟨N1, o1⟩ := N.walk H G hk rfl rfl
  have f1 : FrSame m0 [(336, 344)] st.data.dmem st1.data.dmem := G.frame.mono rfl
  have h1 : Lp _ σ' own vP vQ vC (aB (t + 1)) (aB (t + 1)) (aC (t + 1)) tp tc ss t (dropWs tp tc t ss[t]) st1 := (h.keep (ws' := [(144, aB (t + 1)), (192, rowV t ss[t] 1), (1728, aB (t + 1)), (1280, aB (t + 1)), (504, rowV t ss[t] 3), (512, rowV t ss[t] 4), (112, (tp + BitVec.ofNat 64 (104 * (t + 1))).toNat), (160, rowV t ss[t] 0)] ++ loopW tp tc) N1 f1 o1
    (fun _ hp ↦ by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; tauto) rfl).add (ws' := [(336, aC (t + 1))]) fun p hp ↦ by
      rw [List.mem_singleton.mp hp]
      exact (ofNat_lt (by omega : aC (t + 1) < 2 ^ 64)) ▸ (show WordAt st1.data.dmem (fr m0 336) 8 (BitVec.ofNat 64 (aC (t + 1))).toNat from G.words.1)
  obtain ⟨h2, N2⟩ := h1.next ht'
  obtain ⟨⟨⟨-, -, -, v4, -⟩, hl, hn⟩, -, -, ⟨⟨⟨p1, p2, p3, p4⟩, p5⟩, ⟨⟨q1, q2, q3, q4⟩, q5⟩⟩, -⟩ := h1.tabs t hx ht' (Nat.le_refl t)
  obtain ⟨n1, n2, n3, -, -⟩ := tables_len.2 t hx
  have w : ∀ o v, (o, v) ∈ midWs tp tc t ss[t] → clear [(336, 344)] o 8 = true → o + 8 ≤ 2888 → UsizeAt st1.data.dmem (fr m0 o) v := fun o v hm hc hb ↦ usize_of (f1.word hc hb (h.ws (o, v) hm))
  have e : ∀ o i, off (fr m0 o) i = fr m0 (o + i) := fun o i ↦ (fr_add m0 o i).symm
  obtain ⟨g1, g2, g3, g4, g5, g6, -⟩ := G.regs
  refine cont st1 ⟨⟨h2, N2, fun j hj _ ↦ ?_, ⟨⟨w 528 (rowV t ss[t] 6) (by simp) rfl (by decide), ?_, ?_, p4⟩, p5⟩, ⟨⟨?_, ?_, ?_, q4⟩, q5⟩⟩, g1, g2, g3, g5, g6, g4.trans ((bv_add64 _ _).trans ?_), by omega, by omega⟩ G.pc
  · obtain ⟨u1, u2, -⟩ := hn j (by omega) hj
    refine ⟨ProverAsm.Bus.X64.wordAt_of_usizeAt u1, ?_⟩
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact ProverAsm.Bus.X64.wordAt_of_usizeAt u2
  · rw [e]; exact w 536 (rowV t ss[t] 7) (by simp) rfl (by decide)
  · rw [e, n2]; exact w 544 (rowV t ss[t] 8) (by simp) rfl (by decide)
  · rw [e]; exact w 552 (rowV t ss[t] 9) (by simp) rfl (by decide)
  · rw [e, e]; exact w 560 (rowV t ss[t] 10) (by simp) rfl (by decide)
  · rw [e, e, n3]; exact w 568 (rowV t ss[t] 11) (by simp) rfl (by decide)
  · show ss[t].columns.ptr + 8#64 = ss[t].columns.ptr + BitVec.ofNat 64 0 + BitVec.ofNat 64 8
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

set_option maxHeartbeats 1000000 in
/-- **The drop of the name `i`**: to the next one, or to 4093 after the last. -/
theorem drop_one (hpl : Placed peCode k) (hfree : FreeSpec rt Sr) (hSr : Sr + 2888 + 112 ≤ S) (ht : t < 6) {ht' : t < ss.length} {hx : t < tablesRs.length} {i : Nat} (hi : i < nS t) (A : AtD vP vQ vC tp tc ss ht' hx σ' own i st) (hpc : st.pc = Host.addrOf (k + 4211))
    (next : ∀ st' σ'' own'', AtD vP vQ vC tp tc ss ht' hx σ'' own'' (i + 1) st' → st'.pc = Host.addrOf (k + if i + 1 = nS t then 4093 else 4211) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have N := A.dr.now
  obtain ⟨-, -, c3, -⟩ := cnt_all t ht
  obtain ⟨c1, c2⟩ := A.cap
  have il : i < ss[t].names.length := by omega
  have eB := namesB_cons il
  have cB : ss[t].columns.block 24 = [(ss[t].columns.ptr, 24 * ss[t].columns.cap)] := by unfold Buf.block; rw [ite_eq_right (by omega)]
  have mc : ∀ i', (ss[t].columns.ptr, 24 * ss[t].columns.cap) ∈ namesB ss[t] i' ++ (ss[t].columns.block 24 ++ (ss[t].padding.block 24 ++ ss[t].flushes.blocks)) := fun i' ↦ by rw [cB]; simp
  have mf : ∀ i', ∀ b ∈ ss[t].flushes.blocks, b ∈ namesB ss[t] i' ++ (ss[t].columns.block 24 ++ (ss[t].padding.block 24 ++ ss[t].flushes.blocks)) := fun i' b hb ↦ by simp [hb]
  have mcol : (ss[t].columns.ptr, 24 * ss[t].columns.cap) ∈ own := N.mem _ (List.mem_append_left _ (List.mem_append_left _ (mc i)))
  have sn := mid_seen H N.kept (u := 24 * i) (n := 24) mcol (by omega) (by omega)
  obtain ⟨w1, w2⟩ := A.dr.hd i il (Nat.le_refl i)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at w2
  have a8 : ss[t].columns.ptr + BitVec.ofNat 64 (24 * (i + 1)) + BitVec.ofNat 64 8 = ss[t].columns.ptr + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 32 := by
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
  have eless : ∀ {E : Env}, (Sym.var 23).eval E = BitVec.ofNat 64 (nS t - i) → less.eval E = BitVec.ofNat 64 (nS t - (i + 1)) := fun {E} e ↦ by
    rw [show nS t - (i + 1) = nS t - i - 1 by omega, ← sub_nat (by omega) (by omega), ← e]
    rfl
  have hlast : ∀ {E : Env} {b : Bool}, lastF.eval E = b → (Sym.var 23).eval E = BitVec.ofNat 64 (nS t - i) → (b = true ↔ i + 1 = nS t) := fun {E b} h e ↦ by
    rw [isE_iff h, eless e, show (BusInputs.L 0).eval E = BitVec.ofNat 64 0 from rfl]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Nat.sub_self]⟩
    have := congrArg BitVec.toNat h
    rw [ofNat_lt (by omega), ofNat_lt (by omega)] at this
    omega
  have hcap : ∀ {E : Env} {b : Bool}, (no (.var 25)).eval E = b → (Sym.var 25).eval E = BitVec.ofNat 64 ss[t].names[i].cap → (b = true ↔ ss[t].names[i].cap = 0) := fun {E b} h e ↦ by
    rw [isE_iff h, e, show (BusInputs.L 0).eval E = BitVec.ofNat 64 0 from rfl]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    have := congrArg BitVec.toNat h
    rwa [ofNat_lt (word_lt w1), ofNat_lt (by omega)] at this
  have w1' : WordAt st.data.dmem (ss[t].columns.ptr + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 ss[t].names[i].cap).toNat := by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact word_ofNat w1
  refine go H hpl N.kept okFree1 [0, 0, vP.ptr, BitVec.ofNat 64 (aB (t + 1)), tp, BitVec.ofNat 64 (nS t - i), 0, BitVec.ofNat 64 ss[t].names[i].cap, ss[t].names[i].ptr, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      ss[t].columns.ptr + BitVec.ofNat 64 (24 * i)] 0 rfl rfl hpc (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact sn) (List.pairwise_singleton _ _) (.inl rfl) N.reach ⟨A.r14, A.r13, A.rbp, A.r12, A.r15, A.rbx.trans (by exact (ptr_eval (p := ss[t].columns.ptr + BitVec.ofNat 64 (24 * i)) _ 1 8 rfl).symm), trivial⟩
    ⟨w1', w2, trivial⟩ rfl trivial trivial trivial ⟨trivial, trivial, rfl, trivial⟩ rfl ⟨fun st1 G hk ↦ ?_, fun st1 G hk ↦ ?_, fun st1 G hk ↦ ?_, trivial⟩
  rotate_left 2
  · -- the name's buffer
    have hc0 : ss[t].names[i].cap ≠ 0 := fun h ↦ Bool.false_ne_true ((hcap G.conds.1 rfl).mpr h)
    have D1 := A.dr.walk H (f := 2944) (i' := i) (ws' := dropWs tp tc t ss[t]) [] G hk rfl rfl (G.frame.mono rfl) (fun _ h ↦ h) rfl rfl (Nat.le_refl i) (fun _ ↦ ⟨mc i, by omega⟩) (mf i)
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, -⟩ := G.regs
    refine D1.free H (b := (ss[t].names[i].ptr, 1 * ss[t].names[i].cap)) (Bs' := namesB ss[t] (i + 1) ++ (ss[t].columns.block 24 ++ (ss[t].padding.block 24 ++ ss[t].flushes.blocks))) (i' := i + 1) hfree hSr G.pc.1 ?_ g5 rfl (by omega) (fun _ ↦ ⟨mc (i + 1), by omega⟩) (mf (i + 1)) fun st2 σ2 own2 D2 A2 ↦ ?_
    · rw [eB]
      unfold Buf.block
      rw [ite_eq_right hc0]
      exact .refl _
    have N2 := D2.now
    refine go H hpl N2.kept okFreed1 [0, 0, vP.ptr, BitVec.ofNat 64 (aB (t + 1)), tp, BitVec.ofNat 64 (nS t - i), ss[t].columns.ptr + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 8] 0 rfl rfl (A2.pc.trans G.pc.2) (fun _ hr ↦ absurd hr List.not_mem_nil) List.Pairwise.nil (.inl rfl) N2.reach
      ⟨(A2.regs .r14 rfl).trans g1, (A2.regs .r13 rfl).trans g2, (A2.regs .rbp rfl).trans g3, (A2.regs .r12 rfl).trans g6, (A2.regs .r15 rfl).trans g7, (A2.regs .rbx rfl).trans (g4.trans (by exact ptr_eval _ 1 8 rfl)), trivial⟩ trivial rfl trivial trivial trivial ⟨trivial, trivial, trivial⟩ rfl
      ⟨fun st3 G3 hk3 ↦ ?_, fun st3 G3 hk3 ↦ ?_, trivial⟩
    all_goals
      have D3 := D2.walk H (f := 2936) (i' := i + 1) (ws' := dropWs tp tc t ss[t]) [] G3 hk3 rfl rfl (G3.frame.mono rfl) (fun _ h ↦ h) rfl rfl (Nat.le_refl _) (fun _ ↦ ⟨mc (i + 1), by omega⟩) (mf (i + 1))
      have hq := hlast G3.conds.1 rfl
      obtain ⟨b1, b2, b3, b4, b5, b6, -⟩ := G3.regs
      have e2 : reg st3.data .rbx = ss[t].columns.ptr + BitVec.ofNat 64 (24 * (i + 1)) + BitVec.ofNat 64 8 := by
        rw [b4, a8]
        refine (bv_add64 _ _).trans ?_
        show BitVec.ofNat 64 24 + (ss[t].columns.ptr + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 8) = _
        rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
    · exact next st3 σ2 own2 ⟨D3, b1, b2, b3, b5, b6.trans (eless rfl), e2, A.cap⟩ (by rw [ite_eq_left (hq.mp rfl)]; exact G3.pc)
    · exact next st3 σ2 own2 ⟨D3, b1, b2, b3, b5, b6.trans (eless rfl), e2, A.cap⟩ (by rw [ite_eq_right (fun h ↦ Bool.false_ne_true (hq.mpr h))]; exact G3.pc)
  all_goals
    have hz : ss[t].names[i].cap = 0 := (hcap G.conds.2.1 rfl).mp rfl
    have D1 := A.dr.walk H (f := 2936) (i' := i + 1) (ws' := dropWs tp tc t ss[t]) [] G hk rfl rfl (G.frame.mono rfl) (fun _ h ↦ h) rfl rfl (by omega) (fun _ ↦ ⟨mc i, by omega⟩) (mf i)
    rw [show namesB ss[t] i = namesB ss[t] (i + 1) by rw [eB]; unfold Buf.block; rw [ite_eq_left hz]; rfl] at D1
    have hq := hlast G.conds.1 rfl
    obtain ⟨b1, b2, b3, b4, b5, b6, -⟩ := G.regs
    have e2 := (b4.trans (by exact ptr_eval _ 1 32 rfl)).trans a8.symm
  · exact next st1 σ' own ⟨D1, b1, b2, b3, b5, b6.trans (eless rfl), e2, A.cap⟩ (by rw [ite_eq_left (hq.mp rfl)]; exact G.pc)
  · exact next st1 σ' own ⟨D1, b1, b2, b3, b5, b6.trans (eless rfl), e2, A.cap⟩ (by rw [ite_eq_right (fun h ↦ Bool.false_ne_true (hq.mpr h))]; exact G.pc)

/-- **The drop of the names from `i` on.** -/
theorem drop_from (hpl : Placed peCode k) (hfree : FreeSpec rt Sr) (hSr : Sr + 2888 + 112 ≤ S) (ht : t < 6) {ht' : t < ss.length} {hx : t < tablesRs.length}
    (cont : ∀ st' σ'' own'', AtD vP vQ vC tp tc ss ht' hx σ'' own'' (nS t) st' → st'.pc = Host.addrOf (k + 4093) → Eventually (step1 Host.exe) R st') :
    ∀ n i st σ' own, n + i + 1 = nS t → AtD vP vQ vC tp tc ss ht' hx σ' own i st → st.pc = Host.addrOf (k + 4211) → Eventually (step1 Host.exe) R st
  | 0, i, st, σ', own, hi, A, hpc => drop_one H hpl hfree hSr ht (by omega) A hpc fun st' σ'' own'' A' p' ↦ by
    have e : i + 1 = nS t := by omega
    rw [ite_eq_left e] at p'
    exact cont st' σ'' own'' (e ▸ A') p'
  | n + 1, i, st, σ', own, hi, A, hpc => drop_one H hpl hfree hSr ht (by omega) A hpc fun st' σ'' own'' A' p' ↦ by
    rw [ite_eq_right (by omega)] at p'
    exact drop_from hpl hfree hSr ht cont n (i + 1) st' σ'' own'' (by omega) A' p'

end

#guard_axioms Loop.dropStart
#guard_axioms drop_from

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
