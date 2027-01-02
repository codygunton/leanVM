import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.Owners
import ProverAsm.Heavy

/-!
# The spans, and the buffer of the slices

`Hold.vecs`: from 4547 the sources are freed and the owners are three `Vec`s at 1344 of the frame. `Made.spans`: from 4566 the tables' spans are in a buffer of their own. `Made.buf`: to 4625, where the loop over the columns starts.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.Cut ProverX64V3Clmul.Shim.ProveJoin.BusTables ProverX64V3Clmul.Shim.ProveJoin.Rows
open ProverAsm.Bus.X64.BodyKit hiding FrSame After FrSame.trans FrSame.mono callee_step rt_step pure_step malloc_step free_step
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Protocol.Verifier (Placement)

set_option linter.unusedSectionVars false
set_option maxRecDepth 4000

/-- The owners' three `Vec`s at 1344 and at 1264. -/
abbrev vecs1344 (q0 q1 q2 : BitVec 64) : List (Nat × Nat) := [(1344, 59), (1352, q0.toNat), (1360, 59), (1368, 59), (1376, q1.toNat), (1384, 59), (1392, 49), (1400, q2.toNat), (1408, 49)]
abbrev vecs1264 (q0 q1 q2 : BitVec 64) : List (Nat × Nat) := [(1264, 59), (1272, q0.toNat), (1280, 59), (1288, 59), (1296, q1.toNat), (1304, 59), (1312, 49), (1320, q2.toNat), (1328, 49)]
/-- The three buffers of owners, and what they have. -/
abbrev ownXs (q0 q1 q2 : BitVec 64) : List (BitVec 64 × Nat) := [(q2, 1176), (q1, 1416), (q0, 1416)]
abbrev ownOs (q0 q1 q2 : BitVec 64) : List (BitVec 64 × Nat × Nat) := [(q2, 118, 49), (q1, 59, 59), (q0, 0, 59)]

/-- The tables' spans: each table's first column and its number of columns. -/
def spanV : List Nat := [6, 15, 21, 15, 36, 8, 44, 15, 59, 14, 73, 137]
def SpanTo (d : DataMem) (sp : BitVec 64) (n : Nat) : Prop := ∀ j < n, WordAt d (sp + BitVec.ofNat 64 (8 * j)) 8 (spanV.getD j 0)
/-- The three constants of the spans. -/
def spanC : List (Label × List Nat) := [(".LCPI325_5", [6, 15, 21, 15]), (".LCPI325_6", [36, 8, 44, 15]), (".LCPI325_7", [59, 14, 73, 137])]
def bytes8 (l : List Nat) : List UInt8 := l.flatMap fun b ↦ [b.toUInt8, 0, 0, 0, 0, 0, 0, 0]

theorem span_word : ∀ c ∈ spanC, ∀ t < 4, c.2.getD t 0 < 256 ^ 8 ∧ ∀ i < 8, (bytes8 c.2)[8 * t + i]? = some (UInt8.ofNat (c.2.getD t 0 / 256 ^ i)) := by decide +kernel

theorem SpanTo.keep {d d' : DataMem} {sp : BitVec 64} {n : Nat} (h : SpanTo d sp n) (hs : ∀ i < 8 * n, d'.get? (sp + BitVec.ofNat 64 i) = d.get? (sp + BitVec.ofNat 64 i)) : SpanTo d' sp n := fun j hj ↦
  word_move (h j hj) fun i hi ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hs _ (by omega)

/-- **The placements of the 210 columns** in the block `pl` of `own0`, and the words of the frame that go with them: the stack `q` of `len` words, and the log height `tau` of the KECCAK table. -/
structure PlAt [Host] (m0 : MachineData) (own0 : List (BitVec 64 × Nat)) (d0 : DataMem) (pl q : BitVec 64) (len tau : Nat) (P : List (Option Placement)) (qk : Nat) : Prop where
  ws : Ws m0 d0 [(1984, 210), (1976, pl.toNat), (2048, tau), (1832, q.toNat), (1840, len)]
  block : ∃ z, (pl, z) ∈ own0 ∧ 5040 ≤ z
  entry : ∀ i < 210, match P.getD i none with
    | none => WordAt d0 (pl + BitVec.ofNat 64 (24 * i)) 8 0
    | some p => WordAt d0 (pl + BitVec.ofNat 64 (24 * i)) 8 1 ∧ WordAt d0 (pl + BitVec.ofNat 64 (24 * i + 8)) 8 p.variableCount ∧ WordAt d0 (pl + BitVec.ofNat 64 (24 * i + 16)) 8 p.index
  fits : ∀ i < 210, ∀ p, P.getD i none = some p → p.index + 2 ^ p.variableCount ≤ len
  first : ∃ p, P.getD 5 none = some p ∧ p.index = qk
  slots : ∀ s < 64, qk + s * 2 ^ tau + 2 ^ tau ≤ len
  tau : tau < 64
  small : len < 2 ^ 60

/-- **What the code from the owners on has made**: the owners, and the words of the frame. -/
structure Made [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks W : List (BitVec 64 × Nat)) (m0 : MachineData) (lines' : Nat → BitVec 64 × Nat) (own0 : List (BitVec 64 × Nat)) (d0 : DataMem) (s0 : MachineState)
    (Xs : List (BitVec 64 × Nat)) (os : List (BitVec 64 × Nat × Nat)) (ws : List (Nat × Nat)) (f : Nat) (σ' : RtState) (own : List (BitVec 64 × Nat)) (st : MachineState) : Prop where
  now : Nw rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0 f Xs σ' own st
  mine : ∀ t ∈ os, (t.1, 24 * t.2.2) ∈ Xs ∧ OwnL st.data.dmem t.1 t.2.1 t.2.2
  ws : Ws m0 st.data.dmem ws

/-- The low byte of a word. -/
theorem word_byte {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) (hv : v < 256) : WordAt d a 1 (BitVec.ofNat 64 v).toNat := by
  rw [ofNat_lt (by omega)]
  exact ProverAsm.Runtime.wordAt_of_digits (by omega) fun i hi ↦ h.byte (by omega)

theorem align_eval [Host] {E : Env} {r : Nat} {a : BitVec 64} (hb : E.base r = a) (h : a.toNat % 32 = 0) : ((alignFactAt r 0 32).1.eval E).toNat < (alignFactAt r 0 32).2 := by
  show ((E.base r + BitVec.ofInt 64 0) &&& BitVec.ofNat 64 31).toNat < 1
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hb, BitVec.toNat_and, show (BitVec.ofNat 64 31).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own own'' own0 Xs Xs' Ys : List (BitVec 64 × Nat)} {d0 : DataMem} {k tc f f' : Nat} {s0 st st' : MachineState} {R : MachineState → Prop} {ws ws' : List (Nat × Nat)}

local notation "Now" => Nw rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0
local notation "Hd" => Hold rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0
local notation "Md" => Made rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0

variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

theorem Made.keep {os : List (BitVec 64 × Nat × Nat)} (L : List (Nat × Nat)) (h : Md Xs os ws f σ' own st) (N : Now f' Xs' σ'' own'' st') (hx : ∀ b ∈ Xs, b ∈ Xs') (o : OwnSame (Xs ++ own0) st.data.dmem st'.data.dmem) (hf : FrSame m0 L st.data.dmem st'.data.dmem)
    (hw : ∀ p ∈ ws', p ∈ ws) (hc : ((ws'.map (·.1)).all fun o ↦ clear L o 8 && Nat.ble (o + 8) 2888) = true) : Md Xs' os ws' f' σ'' own'' st' :=
  ⟨N, owns_keep h.mine hx fun b hb ↦ o b (List.mem_append_left _ hb), (h.ws.sub hw).keep hf hc⟩

/-- A word of the frame that no code of the stretch writes. -/
theorem Nw.first_word (N : Now f Xs σ' own st) {o v : Nat} (h : WordAt d0 (fr m0 o) 8 v) (hc : clear runL o 8 = true) (ho : o + 8 ≤ 2888) : WordAt st.data.dmem (fr m0 o) 8 v := N.frame.word hc ho h

/-- **The owners' three `Vec`s**: from 4547 to 4566. -/
theorem Hold.vecs (hpl : Placed peCode k) (F : Libs rt S Sr) {bp q0 q1 q2 : BitVec 64} (h : Hd bp (ownXs q0 q1 q2) (ownOs q0 q1 q2) [(504, 59), (512, q1.toNat), (520, 59), (480, 59), (488, q0.toNat), (496, 59), (80, bp.toNat), (144, 167), (72, 59), (88, 59), (136, 49)] 2936 σ' own st) (hpc : st.pc = Host.addrOf (k + 4547))
    (r1 : reg st.data .rax = q2) (r2 : reg st.data .r12 = 49#64) (r3 : reg st.data .r15 = 49#64)
    (cont : ∀ st' σ'' own'', Md (ownXs q0 q1 q2) (ownOs q0 q1 q2) (vecs1344 q0 q1 q2) 2936 σ'' own'' st' → st'.pc = Host.addrOf (k + 4566) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hSr : Sr + 2888 + 112 ≤ S := by have := F.room; omega
  have N := h.now
  have V := h.ws
  refine go H hpl N.kept okSrcF [q2, bp, q0, q1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, gotAddr "free"] 0 rfl rfl hpc (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact got_seen H N.kept (by decide)) (List.pairwise_singleton _ _) (.inl rfl) N.reach ⟨r1, r2, r3, trivial⟩
    ⟨V (144, 167) (by simp), V (80, bp.toNat) (by simp), got_word H N.kept (by decide), V (480, 59) (by simp), V (488, q0.toNat) (by simp), V (496, 59) (by simp), V (504, 59) (by simp), V (512, q1.toNat) (by simp), V (520, 59) (by simp), trivial⟩ rfl ⟨rfl, trivial⟩ trivial trivial ⟨rfl, trivial⟩ rfl
    ⟨fun st1 G k1 ↦ ?_, trivial⟩
  obtain ⟨N1, O1⟩ := N.walk H G k1 rfl rfl
  have V1 : Ws m0 st1.data.dmem (vecs1344 q0 q1 q2) := by
    obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, -⟩ := G.words
    exact Ws.cons y1 (Ws.cons y2 (Ws.cons y3 (Ws.cons y4 (Ws.cons y5 (Ws.cons y6 (Ws.cons y7 (Ws.cons y8 (Ws.cons y9 fun _ h ↦ absurd h List.not_mem_nil))))))))
  refine N1.free H (b := (bp, 2672)) (Xs' := ownXs q0 q1 q2) F.free hSr G.pc.1 (.refl _) G.regs.1 fun st2 σ2 own2 N2 A2 O2 ↦ ?_
  have OM := owns_keep h.mine (fun _ h ↦ h) fun b hb ↦ O1 b (List.mem_append_left _ (List.mem_cons_of_mem _ hb))
  exact cont st2 σ2 own2 ⟨N2, owns_keep OM (fun _ h ↦ h) fun b hb ↦ O2 b (List.mem_append_left _ hb), V1.keep (L := []) A2.frame rfl⟩ (A2.pc.trans G.pc.2)

/-- The regions of a piece of the spans. -/
theorem span_regions {f : Nat} (h : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines' own st.data) {sp : BitVec 64} (hs : (sp, 96) ∈ own) {c : Label × List Nat} (Ro : RoAt S σ T pool wp tb cell sc blocks rw m0 [(addrOf c.1, 32)]) :
    (∀ r ∈ [(sp, 96), (addrOf c.1, 32)], Seen S m0 st.data.dmem r) ∧ [(sp, 96), (addrOf c.1, 32)].Pairwise (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) := by
  have s1 := own_seen H h hs
  obtain ⟨s2, a2⟩ := ro_seen H h Ro (List.mem_singleton_self _) (show 0 < 32 by decide)
  refine ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact s1
    · rw [List.mem_singleton.mp hr]; exact s2
  · rw [List.mem_singleton.mp hr]
    exact a2 _ _ hs s1 fun _ h ↦ h

theorem span_consts {f : Nat} (h : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines' own st.data) {c : Label × List Nat} (hc : c ∈ spanC) (Ro : RoAt S σ T pool wp tb cell sc blocks rw m0 [(addrOf c.1, 32)]) (hB : BytesAt m0.dmem (addrOf c.1) (bytes8 c.2)) :
    ∀ t < 4, WordAt st.data.dmem (addrOf c.1 + BitVec.ofNat 64 (8 * t)) 8 (BitVec.ofNat 64 (c.2.getD t 0)).toNat := fun t ht ↦ word_ofNat (Ro.word H h (List.mem_singleton_self _) (by simp only; omega) (table_word hB (span_word c hc t ht).1 (span_word c hc t ht).2))

/-- From 4572 to 4574: four words of the spans. -/
theorem span_1 (hpl : Placed peCode k) (RC : ∀ c ∈ spanC, RoAt S σ T pool wp tb cell sc blocks rw m0 [(addrOf c.1, 32)] ∧ BytesAt m0.dmem (addrOf c.1) (bytes8 c.2) ∧ (addrOf c.1).toNat % 32 = 0) {sp q0 q1 q2 : BitVec 64} (M : Md ((sp, 96) :: ownXs q0 q1 q2) (ownOs q0 q1 q2) (vecs1344 q0 q1 q2) 2936 σ' own st) (hS : SpanTo st.data.dmem sp 0) (hpc : st.pc = Host.addrOf (k + 4572)) (r1 : reg st.data .rax = sp)
    (cont : ∀ st', Md ((sp, 96) :: ownXs q0 q1 q2) (ownOs q0 q1 q2) (vecs1344 q0 q1 q2) 2936 σ' own st' → SpanTo st'.data.dmem sp 4 → st'.pc = Host.addrOf (k + 4574) → reg st'.data .rax = sp → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have N := M.now
  have ms : (sp, 96) ∈ own := N.mem _ (by simp)
  obtain ⟨Ro, hB, hA⟩ := RC (".LCPI325_5", [6, 15, 21, 15]) (by simp [spanC])
  obtain ⟨hr, hp⟩ := span_regions H N.kept ms Ro
  have B := span_consts H N.kept (c := (".LCPI325_5", [6, 15, 21, 15])) (by simp [spanC]) Ro hB
  refine goB H hpl N.kept okSpan1 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, sp, addrOf ".LCPI325_5"] 96 rfl rfl hpc hr hp (.inr ⟨_, rfl, Nat.le_refl _, fun _ h ↦ ⟨_, ms, h⟩⟩) N.reach ⟨r1.trans (by exact ((ptr_eval (p := sp) _ 1 0 rfl).trans (BitVec.add_zero _)).symm), trivial⟩
    ⟨B 0 (by omega), B 1 (by omega), B 2 (by omega), B 3 (by omega), trivial⟩ rfl ⟨rfl, trivial⟩ trivial (fun p hp ↦ ?_) trivial ⟨trivial, trivial⟩ rfl ⟨fun st1 G k1 ↦ ?_, trivial⟩
  · rw [List.mem_singleton.mp hp]
    exact align_eval rfl hA
  obtain ⟨N1, o1, o2⟩ := N.write H (b := (sp, 96)) (a := sp) (z := 96) (lo := 0) (hi := 32) (u := 0) G k1 (by simp) rfl (BitVec.add_zero _).symm (by simp) rfl rfl
  obtain ⟨x1, x2, x3, x4, -⟩ := G.words

  refine cont st1 ⟨N1, fun t ht ↦ ⟨(M.mine t ht).1, (M.mine t ht).2.keep (Nat.le_refl _) fun q hq ↦ ?_⟩, (M.ws.keep (L := []) (G.frame.mono rfl) rfl)⟩ (fun j hj ↦ ?_) G.pc (G.regs.1.trans ((ptr_eval (p := sp) _ 1 0 rfl).trans (BitVec.add_zero _)))
  · refine o1 _ (List.mem_append_left _ (M.mine t ht).1) (fun e ↦ ?_) q hq
    have hx : (t.1, 24 * t.2.2) ∈ ownXs q0 q1 q2 := by
      simp only [ownOs, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> simp
    exact (List.nodup_cons.mp N.nd).1 (List.mem_append_left _ (e ▸ hx))
  · by_cases hx : j < 0
    · exact (hS.keep fun i hi ↦ o2 i (by simp only; omega) (.inl (by omega))) j hx
    · have e : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases e with rfl | rfl | rfl | rfl
      · exact x1
      · exact x2
      · exact x3
      · exact x4

/-- From 4574 to 4576: four words of the spans. -/
theorem span_2 (hpl : Placed peCode k) (RC : ∀ c ∈ spanC, RoAt S σ T pool wp tb cell sc blocks rw m0 [(addrOf c.1, 32)] ∧ BytesAt m0.dmem (addrOf c.1) (bytes8 c.2) ∧ (addrOf c.1).toNat % 32 = 0) {sp q0 q1 q2 : BitVec 64} (M : Md ((sp, 96) :: ownXs q0 q1 q2) (ownOs q0 q1 q2) (vecs1344 q0 q1 q2) 2936 σ' own st) (hS : SpanTo st.data.dmem sp 4) (hpc : st.pc = Host.addrOf (k + 4574)) (r1 : reg st.data .rax = sp)
    (cont : ∀ st', Md ((sp, 96) :: ownXs q0 q1 q2) (ownOs q0 q1 q2) (vecs1344 q0 q1 q2) 2936 σ' own st' → SpanTo st'.data.dmem sp 8 → st'.pc = Host.addrOf (k + 4576) → reg st'.data .rax = sp → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have N := M.now
  have ms : (sp, 96) ∈ own := N.mem _ (by simp)
  obtain ⟨Ro, hB, hA⟩ := RC (".LCPI325_6", [36, 8, 44, 15]) (by simp [spanC])
  obtain ⟨hr, hp⟩ := span_regions H N.kept ms Ro
  have B := span_consts H N.kept (c := (".LCPI325_6", [36, 8, 44, 15])) (by simp [spanC]) Ro hB
  refine goB H hpl N.kept okSpan2 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, sp, addrOf ".LCPI325_6"] 96 rfl rfl hpc hr hp (.inr ⟨_, rfl, Nat.le_refl _, fun _ h ↦ ⟨_, ms, h⟩⟩) N.reach ⟨r1.trans (by exact ((ptr_eval (p := sp) _ 1 0 rfl).trans (BitVec.add_zero _)).symm), trivial⟩
    ⟨B 0 (by omega), B 1 (by omega), B 2 (by omega), B 3 (by omega), trivial⟩ rfl ⟨rfl, trivial⟩ trivial (fun p hp ↦ ?_) trivial ⟨trivial, trivial⟩ rfl ⟨fun st1 G k1 ↦ ?_, trivial⟩
  · rw [List.mem_singleton.mp hp]
    exact align_eval rfl hA
  obtain ⟨N1, o1, o2⟩ := N.write H (b := (sp, 96)) (a := sp) (z := 96) (lo := 32) (hi := 64) (u := 0) G k1 (by simp) rfl (BitVec.add_zero _).symm (by simp) rfl rfl
  obtain ⟨x1, x2, x3, x4, -⟩ := G.words

  refine cont st1 ⟨N1, fun t ht ↦ ⟨(M.mine t ht).1, (M.mine t ht).2.keep (Nat.le_refl _) fun q hq ↦ ?_⟩, (M.ws.keep (L := []) (G.frame.mono rfl) rfl)⟩ (fun j hj ↦ ?_) G.pc (G.regs.1.trans ((ptr_eval (p := sp) _ 1 0 rfl).trans (BitVec.add_zero _)))
  · refine o1 _ (List.mem_append_left _ (M.mine t ht).1) (fun e ↦ ?_) q hq
    have hx : (t.1, 24 * t.2.2) ∈ ownXs q0 q1 q2 := by
      simp only [ownOs, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> simp
    exact (List.nodup_cons.mp N.nd).1 (List.mem_append_left _ (e ▸ hx))
  · by_cases hx : j < 4
    · exact (hS.keep fun i hi ↦ o2 i (by simp only; omega) (.inl (by omega))) j hx
    · have e : j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases e with rfl | rfl | rfl | rfl
      · exact x1
      · exact x2
      · exact x3
      · exact x4

/-- From 4576 to 4579: four words of the spans. -/
theorem span_3 (hpl : Placed peCode k) (RC : ∀ c ∈ spanC, RoAt S σ T pool wp tb cell sc blocks rw m0 [(addrOf c.1, 32)] ∧ BytesAt m0.dmem (addrOf c.1) (bytes8 c.2) ∧ (addrOf c.1).toNat % 32 = 0) {sp q0 q1 q2 : BitVec 64} (M : Md ((sp, 96) :: ownXs q0 q1 q2) (ownOs q0 q1 q2) (vecs1344 q0 q1 q2) 2936 σ' own st) (hS : SpanTo st.data.dmem sp 8) (hpc : st.pc = Host.addrOf (k + 4576)) (r1 : reg st.data .rax = sp)
    (cont : ∀ st', Md ((sp, 96) :: ownXs q0 q1 q2) (ownOs q0 q1 q2) ((96, sp.toNat) :: vecs1344 q0 q1 q2) 2936 σ' own st' → SpanTo st'.data.dmem sp 12 → st'.pc = Host.addrOf (k + 4579) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have N := M.now
  have ms : (sp, 96) ∈ own := N.mem _ (by simp)
  obtain ⟨Ro, hB, hA⟩ := RC (".LCPI325_7", [59, 14, 73, 137]) (by simp [spanC])
  obtain ⟨hr, hp⟩ := span_regions H N.kept ms Ro
  have B := span_consts H N.kept (c := (".LCPI325_7", [59, 14, 73, 137])) (by simp [spanC]) Ro hB
  refine goB H hpl N.kept okSpan3 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, sp, addrOf ".LCPI325_7"] 96 rfl rfl hpc hr hp (.inr ⟨_, rfl, Nat.le_refl _, fun _ h ↦ ⟨_, ms, h⟩⟩) N.reach ⟨r1.trans (by exact ((ptr_eval (p := sp) _ 1 0 rfl).trans (BitVec.add_zero _)).symm), trivial⟩
    ⟨B 0 (by omega), B 1 (by omega), B 2 (by omega), B 3 (by omega), trivial⟩ rfl ⟨rfl, trivial⟩ trivial (fun p hp ↦ ?_) trivial ⟨trivial, trivial⟩ rfl ⟨fun st1 G k1 ↦ ?_, trivial⟩
  · rw [List.mem_singleton.mp hp]
    exact align_eval rfl hA
  obtain ⟨N1, o1, o2⟩ := N.write H (b := (sp, 96)) (a := sp) (z := 96) (lo := 64) (hi := 96) (u := 0) G k1 (by simp) rfl (BitVec.add_zero _).symm (by simp) rfl rfl
  obtain ⟨x0, x1, x2, x3, x4, -⟩ := G.words

  refine cont st1 ⟨N1, fun t ht ↦ ⟨(M.mine t ht).1, (M.mine t ht).2.keep (Nat.le_refl _) fun q hq ↦ ?_⟩, (Ws.cons ((congrArg (fun v : BitVec 64 ↦ WordAt st1.data.dmem (fr m0 96) 8 v.toNat) ((ptr_eval (p := sp) _ 1 0 rfl).trans (BitVec.add_zero _))).mp x0) (M.ws.keep (L := [(96, 104)]) (G.frame.mono rfl) rfl))⟩ (fun j hj ↦ ?_) G.pc
  · refine o1 _ (List.mem_append_left _ (M.mine t ht).1) (fun e ↦ ?_) q hq
    have hx : (t.1, 24 * t.2.2) ∈ ownXs q0 q1 q2 := by
      simp only [ownOs, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> simp
    exact (List.nodup_cons.mp N.nd).1 (List.mem_append_left _ (e ▸ hx))
  · by_cases hx : j < 8
    · exact (hS.keep fun i hi ↦ o2 i (by simp only; omega) (.inl (by omega))) j hx
    · have e : j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by omega
      rcases e with rfl | rfl | rfl | rfl
      · exact x1
      · exact x2
      · exact x3
      · exact x4

/-- **The spans**: from 4566 to 4579. -/
theorem Made.spans (hpl : Placed peCode k) (F : Libs rt S Sr) (E : Ends s0 k R) (RC : ∀ c ∈ spanC, RoAt S σ T pool wp tb cell sc blocks rw m0 [(addrOf c.1, 32)] ∧ BytesAt m0.dmem (addrOf c.1) (bytes8 c.2) ∧ (addrOf c.1).toNat % 32 = 0) {q0 q1 q2 : BitVec 64} (M : Md (ownXs q0 q1 q2) (ownOs q0 q1 q2) (vecs1344 q0 q1 q2) 2936 σ' own st) (hpc : st.pc = Host.addrOf (k + 4566))
    (cont : ∀ st' σ'' own'' sp, Md ((sp, 96) :: ownXs q0 q1 q2) (ownOs q0 q1 q2) ((96, sp.toNat) :: vecs1344 q0 q1 q2) 2936 σ'' own'' st' → SpanTo st'.data.dmem sp 12 → st'.pc = Host.addrOf (k + 4579) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hSr : Sr + 2888 + 112 ≤ S := by have := F.room; omega
  have N := M.now
  refine go H hpl N.kept okSpA [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, gotAddr "malloc"] 0 rfl rfl hpc (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact got_seen H N.kept (by decide)) (List.pairwise_singleton _ _) (.inl rfl) N.reach trivial ⟨got_word H N.kept (by decide), trivial⟩ rfl ⟨rfl, trivial⟩ trivial trivial ⟨rfl, trivial⟩ rfl ⟨fun st1 G k1 ↦ ?_, trivial⟩
  obtain ⟨N1, O1⟩ := N.walk H G k1 rfl rfl
  have M1 := M.keep H [] (ws' := vecs1344 q0 q1 q2) N1 (fun _ h ↦ h) O1 (G.frame.mono rfl) (fun _ h ↦ h) rfl
  refine N1.malloc H (n := 96) F.malloc hSr G.pc.1 (congrArg BitVec.toNat G.regs.1) (by omega) (fun st2 hz why A2 σ2 K2 ↦ ?_) fun st2 σ2 own2 hz hal N2 A2 O2 ↦ ?_
  · refine go H hpl K2 okSpN [reg st2.data .rax] 0 rfl rfl (A2.pc.trans G.pc.2) (fun _ hr ↦ absurd hr List.not_mem_nil) List.Pairwise.nil (.inl rfl) (s0 := st2) (.refl _) ⟨rfl, trivial⟩ trivial rfl trivial trivial trivial ⟨rfl, trivial, trivial⟩ rfl
      ⟨fun st3 G3 _ ↦ E.refused (c := ("malloc", 4570)) (by simp) A2 G.pc.2 hz G3.reach (.inl ⟨G3.pc.1, by rw [G3.regs.1]; exact (by decide : (8#64 : BitVec 64) ≠ 0), why⟩), fun st3 G3 _ ↦ absurd ((isZ_iff G3.conds.1).mpr hz) (by decide), trivial⟩
  have M2 := M1.keep H [] (ws' := vecs1344 q0 q1 q2) N2 (fun _ h ↦ List.mem_cons_of_mem _ h) O2 (A2.frame.mono rfl) (fun _ h ↦ h) rfl
  refine go H hpl N2.kept okSpN [reg st2.data .rax] 0 rfl rfl (A2.pc.trans G.pc.2) (fun _ hr ↦ absurd hr List.not_mem_nil) List.Pairwise.nil (.inl rfl) N2.reach ⟨rfl, trivial⟩ trivial rfl trivial trivial trivial ⟨rfl, trivial, trivial⟩ rfl
    ⟨fun st3 G3 _ ↦ absurd ((isZ_iff G3.conds.1).mp rfl) hz, fun st3 G3 k3 ↦ ?_, trivial⟩
  obtain ⟨N3, O3⟩ := N2.walk H G3 k3 rfl rfl
  have M3 := M2.keep H [] (ws' := vecs1344 q0 q1 q2) N3 (fun _ h ↦ h) O3 (G3.frame.mono rfl) (fun _ h ↦ h) rfl
  exact span_1 H hpl RC M3 (fun _ h ↦ absurd h (Nat.not_lt_zero _)) G3.pc G3.regs.1 fun _ M4 S4 p4 r4 ↦ span_2 H hpl RC M4 S4 p4 r4 fun _ M5 S5 p5 r5 ↦ span_3 H hpl RC M5 S5 p5 r5 fun st6 M6 S6 p6 ↦ cont st6 σ2 own2 _ M6 S6 p6

end

#guard_axioms Hold.vecs
#guard_axioms Made.spans

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
