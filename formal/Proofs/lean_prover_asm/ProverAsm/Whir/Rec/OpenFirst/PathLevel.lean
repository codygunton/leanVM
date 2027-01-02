module

public import ProverAsm.Whir.Rec.OpenFirst.PathLoop
public import ProverAsm.Whir.Rec.OpenFirst.PathHalve
import all ProverAsm.Whir.Rec.OpenFirst.PathDrop
import all ProverAsm.Whir.Rec.OpenFirst.PathWalks
import ProverAsm.Whir.Rec.OpenFirst.Fill
import ProverAsm.Whir.Rec.OpenFirst.FillRow
import ProverAsm.Whir.Rec.OpenFirst.Groups
import ProverAsm.Whir.Rec.OpenFirst.LocalClimb
import ProverAsm.Whir.Rec.OpenFirst.RowCopy
import ProverX64V3Clmul.Whir.Open.HeapWalk.Block
import ProverAsm.Heavy

/-!
# The openings of level 0: the loop over the tree's levels (x86-64)

- `LevelsCx`: what stays over the levels. `LevAt`: the state at the loop's head, directive 4010.
- `level_head` (4010 to 4053), `level_up` (4137 to 4003: the known nodes become their parents), `levels_from`: from the head to 4284, where the list has all tokens.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding setAt setAt_ne digestBytes
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Whir.Rec.Kit ProverX64V3Clmul.Whir.Open ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverX64V3Clmul.Whir.Open.GrowVecs (GrowVecsSpec)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverAsm.Model.Merkle (Known openLevel dedupByKey)
open LeanVM.Protocol.KeccakHash (digestBytes)
open LeanVM.Protocol

set_option linter.unusedSectionVars false

@[expose] public section

/-- The numbers of level `l`, where the code's words do not depend on which side of the cut it is. -/
def LevelsCx.levN (P : PathN) (l : Nat) : LevN := ⟨l, 0, P.c - l, 2 * 2 ^ P.h / 2 ^ P.c - 2 * 2 ^ P.h / 2 ^ l, 2 * P.n - 2 * P.n / 2 ^ l, 0, 0⟩

/-- **What stays over the levels.** `pos` are the positions, `nd l` the digests of level `l`; each digest that the opening reads is in the tree, from the cut up, or in the local tree, below it. -/
structure LevelsCx (own1 : List (BitVec 64 × Nat)) (P : PathN) (mS : MachineData) (pos : List Nat) (nd : Nat → Nat → Digest256) : Prop where
  h : 0 < P.h ∧ P.h ≤ 39 ∧ P.c ≤ 8 ∧ P.c ≤ P.h
  n : P.n ≤ 2 ^ 40
  some : pos ≠ []
  few : pos.length ≤ 1000
  cap : 8 * pos.length ≤ P.cS
  lt : ∀ p ∈ pos, p < 2 ^ P.h
  tree : ∃ cN, (P.np, cN) ∈ own1 ∧ 32 * P.nl ≤ cN ∧ P.nl ≤ 2 ^ 41
  up : ∀ l < P.h, P.c ≤ l → ∀ p ∈ pos, (LevelsCx.levN P l).tb + (p >>> l ^^^ 1) < P.nl ∧
    BytesAt mS.dmem (P.np + BitVec.ofNat 64 (32 * ((LevelsCx.levN P l).tb + (p >>> l ^^^ 1)))) (digestBytes (nd l (p >>> l ^^^ 1)))
  loc : 0 < P.c → (0 < P.g ∧ P.g ≤ 1000 ∧ P.fl ≤ 2 ^ 41) ∧ (∃ cL, (P.lp, cL) ∈ own1 ∧ 32 * P.fl ≤ cL) ∧ (∃ cG, (P.wp, cG) ∈ own1 ∧ 8 * P.g ≤ cG) ∧ Has P.g P.gs P.wp mS ∧ ∀ i j, i < j → j < P.g → P.gs i < P.gs j
  down : ∀ l < P.c, ∀ p ∈ pos, ∃ j, InLocal P (LevelsCx.levN P l) mS (nd l) (p >>> l ^^^ 1) j

/-- **The head of level `l`**: `acc` are the tokens so far and the known nodes. -/
structure LevAt [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat)
    (own1 : List (BitVec 64 × Nat)) (P : PathN) (mS : MachineData) (pos : List Nat) (l : Nat) (acc : List (List UInt8) × List Nat) (σ' : RtState) (tp : BitVec 64) (tc : Nat) (ts : List (BitVec 64 × List UInt8)) (m : MachineData) : Prop where
  path : PathAt rt S σ T pool wp tb cell sc blocks ps m0 lines own1 P mS recFrame [] σ' tp tc ts acc.2 m
  lev : FrWord m0 16 l m
  toks : ts.map (·.2) = acc.1
  rbp : reg m .rbp = P.sp
  r8 : reg m .r8 = BitVec.ofNat 64 acc.2.length
  r10 : reg m .r10 = BitVec.ofNat 64 P.c
  rsi : reg m .rsi = fr m0 3136

end

public section

theorem known_few {pos ks : List Nat} {l : Nat} (h : Known pos l ks) : ks.length ≤ pos.length := by
  have h1 : ks.Nodup := h.1.imp fun h ↦ Nat.ne_of_lt h
  have h2 : ∀ x ∈ ks, x ∈ pos.map (· >>> l) := fun x hx ↦ List.mem_map.mpr ((h.2 x).mp hx)
  simpa using (h1.subperm h2).length_le

theorem known_pos {pos ks : List Nat} {l : Nat} (h : Known pos l ks) (h0 : pos ≠ []) : 0 < ks.length := by
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ h0
  exact List.length_pos_of_mem ((h.2 _).mpr ⟨p, hp, rfl⟩)

/-- The known nodes of the next level. -/
theorem known_next {pos : List Nat} {l : Nat} {nd : Nat → Nat → Digest256} {acc : List (List UInt8) × List Nat} (h : Known pos l acc.2) : Known pos (l + 1) (openLevel nd acc l).2 := by
  have e : (openLevel nd acc l).2 = ProverAsm.Model.Merkle.dedupAdjacent (acc.2.map (· / 2)) := by
    show (dedupByKey (· >>> 1) acc.2).map (· >>> 1) = _
    rw [ProverAsm.Model.Merkle.map_dedupByKey]
    congr 1
  rw [e]
  refine ⟨ProverAsm.Model.Merkle.dedupAdjacent_sorted (ProverAsm.Model.Merkle.sorted_map_div h.1), fun x ↦ ?_⟩
  rw [ProverAsm.Model.Merkle.mem_dedupAdjacent]
  exact ProverAsm.Model.Merkle.known_up h x

theorem getD_lt {ks : List Nat} (h : ks.Pairwise (· < ·)) : ∀ i j, i < j → j < ks.length → ks.getD i 0 < ks.getD j 0 := fun i j hij hj ↦ by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (Nat.lt_trans hij hj)]
  exact List.pairwise_iff_getElem.mp h i j _ hj hij

/-- The distance to the cut, as the code makes it. -/
theorem dist_eval [Host] {E : Env} {a b : NativeRustcX64.Sym} {c l : Nat} (ha : a.eval E = BitVec.ofNat 64 c) (hb : b.eval E = BitVec.ofNat 64 l) (hc : c ≤ 8) (hl : l < c) :
    (NativeRustcX64.Sym.bin .and .W32 (.bin .sub .W32 (.un .trunc .W32 a) b) (.lit 63)).eval E = BitVec.ofNat 64 (c - l) := by
  have h : ∀ c < 9, ∀ l < c, BinOp.apply .and .W32 (BinOp.apply .sub .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 c)) (BitVec.ofNat 64 l)) (BitVec.ofNat 64 63) = BitVec.ofNat 64 (c - l) := by decide +kernel
  show BinOp.apply .and .W32 (BinOp.apply .sub .W32 (UnOp.apply .trunc .W32 (a.eval E)) (b.eval E)) (BitVec.ofNat 64 63) = _
  rw [ha, hb]
  exact h c (by omega) l hl

/-- The mask of a group. -/
theorem mask_word [Host] {E : Env} {a : NativeRustcX64.Sym} {w : Nat} (ha : a.eval E = BitVec.ofNat 64 w) (hw : w ≤ 8) :
    (NativeRustcX64.Sym.bin .shl .W64 (.lit 18446744073709551615) a).eval E = BitVec.ofNat 64 (2 ^ 64 - 2 ^ w) := by
  have h : ∀ w < 9, BinOp.apply .shl .W64 (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 w) = BitVec.ofNat 64 (2 ^ 64 - 2 ^ w) := by decide +kernel
  show BinOp.apply .shl .W64 (BitVec.ofNat 64 18446744073709551615) (a.eval E) = _
  rw [ha]
  exact h w (by omega)

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 mS : MachineData} {lines : Nat → BitVec 64 × Nat} {own1 : List (BitVec 64 × Nat)} {P : PathN} {tp : BitVec 64} {tc l : Nat} {ts : List (BitVec 64 × List UInt8)}
  {pos : List Nat} {nd : Nat → Nat → Digest256} {acc : List (List UInt8) × List Nat} {k : Nat} {s0 st : MachineState} {Z : MachineState → Prop}

local notation "Path'" => PathAt rt S σ T pool wp tb cell sc blocks ps m0 lines own1 P mS
local notation "Lev'" => LevAt rt S σ T pool wp tb cell sc blocks ps m0 lines own1 P mS pos
local notation "Go" => Eventually (step1 Host.exe)

/-- **Other known nodes** are in their block; all else that is held is as it was. -/
theorem PathAt.renum {ks ks' : List Nat} {m m' : MachineData} (h : Path' recFrame [] σ' tp tc ts ks m)
    (hM : Mid rt S σ T pool wp tb cell sc blocks ps m0 σ' lines ([] ++ (tokBs ts ++ (tp, 24 * tc) :: (P.sp, P.cS) :: own1)) m [] ((ps, proverStateBytes) :: (tokBs ts ++ (tp, 24 * tc) :: own1)) recFrame m')
    (hn : Has ks'.length (fun i ↦ ks'.getD i 0) P.sp m') : Path' recFrame [] σ' tp tc ts ks' m' := by
  have hf := hM.frame
  have hs := hM.same
  have hle := h.le
  have w : ∀ {o v : Nat}, o ∈ 1168 :: 1176 :: 1184 :: pathO → FrWord m0 o v m → FrWord m0 o v m' := fun {o v} ho hw ↦ by
    have := List.all_eq_true.mp (show (1168 :: 1176 :: 1184 :: pathO).all (fun o ↦ clear [] o && Nat.ble (o + 8) 7832) = true by decide) _ ho
    simp only [Bool.and_eq_true, Nat.ble_eq] at this
    exact hf.frWord hw this.1 this.2
  have mt : (tp, 24 * tc) ∈ (ps, proverStateBytes) :: (tokBs ts ++ (tp, 24 * tc) :: own1) := List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
  exact {
    kept := hM.kept
    frame := (h.frame.trans hf).mono (by decide)
    same := h.same.trans (hs.sub fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self) fun hb ↦ List.mem_cons_of_mem _ (by simp [hb]))
    words := fun p hp ↦ w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (PathN.mem hp)))) (h.words p hp)
    toks := h.toks.keep (fun i hi ↦ hs _ mt _ (inRange_lt' (by show i < 24 * tc; omega))) fun x hx q hq ↦ hs x (List.mem_cons_of_mem _ (List.mem_append_left _ hx)) q hq
    cap := w (by simp) h.cap
    ptr := w (by simp) h.ptr
    len := w (by simp) h.len
    le := h.le
    nums := hn
    r14 := hM.r14.trans h.r14 }

variable (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hp : Placed recCode k) (hS : recFrame + 8 ≤ S) (C : LevelsCx own1 P mS pos nd)
include H hAr hp hS C

/-- **The known nodes become their parents**: from 4137 to 4003. -/
theorem level_up {N : LevN} {ks : List Nat} (hkn : Known pos l ks) (hK : N.K = ks.length) (h : SibAt rt S σ T pool wp tb cell sc blocks ps m0 lines own1 P mS N ks σ' tp tc ts st.data) (hg : SibRegs m0 P N N.e st.data)
    (hpc : st.pc = Host.addrOf (k + 4137)) (hr : Reaches s0 st)
    (cont : ∀ st' w, st'.pc = Host.addrOf (k + 4003) → w = ((dedupByKey (· >>> 1) ks).map (· >>> 1)).length → Path' recFrame [] σ' tp tc ts ((dedupByKey (· >>> 1) ks).map (· >>> 1)) st'.data → FrWord m0 16 N.l st'.data →
      reg st'.data .rbp = P.sp → reg st'.data .rax = BitVec.ofNat 64 w → reg st'.data .r15 = P.pv → reg st'.data .rbx = P.tag → reg st'.data .r10 = BitVec.ofNat 64 P.c → reg st'.data .rsi = fr m0 3136 → Reaches s0 st' → Go Z st') : Go Z st := by
  have hfewp := C.few; have hcp := C.cap
  have hfew := known_few hkn
  have h0 := known_pos hkn C.some
  obtain ⟨m1, m2, m3, hnd⟩ := h.path.mem
  let own := [] ++ (tokBs ts ++ (tp, 24 * tc) :: (P.sp, P.cS) :: own1)
  have hsub : ∀ b ∈ tokBs ts ++ (tp, 24 * tc) :: own1, b ∈ own := fun b hb ↦ by
    simp only [own, List.nil_append, List.mem_append, List.mem_cons] at hb ⊢
    grind
  have hoff : (P.sp, P.cS) ∉ tokBs ts ++ (tp, 24 * tc) :: own1 := fun hb ↦ by
    simp only [List.nil_append, List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons] at hnd hb
    grind
  have D : DropCx own (tokBs ts ++ (tp, 24 * tc) :: own1) P.sp P.cS ks.length := ⟨m2, hoff, by omega, by omega, hsub⟩
  have w360 : FrWord m0 360 (8 * ks.length) st.data := by
    have := h.lev (360, 8 * N.K) (by simp [LevN.words])
    rw [hK] at this
    exact this
  have w7824 : FrWord m0 7824 P.pv.toNat st.data := h.path.word (p := (7824, P.pv.toNat)) 13 rfl
  have w72 : FrWord m0 72 P.tag.toNat st.data := h.path.word (p := (72, P.tag.toNat)) 1 rfl
  have w192 : FrWord m0 192 (0 - 8#64 - P.sp).toNat st.data := h.path.word (p := (192, (0 - 8#64 - P.sp).toNat)) 4 rfl
  refine drop_sibs H hAr hS hp D h0 (Mid.start h.path.kept) ⟨rfl, rfl⟩ h.path.nums w360 w7824 w72 hpc hg.rbp (hK ▸ hg.r8) hr
    fun st1 w G hpc1 h1 hD hax hcx hr1 ↦ ?_
  have w0 := hD.pos
  have wn := hD.le
  have D2 : DropCx own (tokBs ts ++ (tp, 24 * tc) :: own1) P.sp P.cS w := ⟨m2, hoff, by omega, by omega, hsub⟩
  have hkeys : ((List.range w).map fun i ↦ G i >>> 1) = (dedupByKey (· >>> 1) ks).map (· >>> 1) := by
    have e : (List.range ks.length).map (fun i ↦ ks.getD i 0) = ks := by
      refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
      rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
      rfl
    have := hD.kept
    rw [e] at this
    rw [← this, List.map_map]
    rfl
  have hlen : w = ((dedupByKey (· >>> 1) ks).map (· >>> 1)).length := by rw [← hkeys]; simp
  refine halve_nodes (v := ![P.pv, P.tag]) (G := G) H hAr hS hp D2 w0 w192 hpc1 ⟨h1.mid, h1.kept, fun i hi ↦ ?_, h1.rbp, hax, h1.r15, h1.rbx, hcx⟩ hr1 fun st2 hpc2 h2 hr2 ↦ ?_
  · rw [show halved G 0 i = G i from ite_eq_right (Nat.not_lt_zero i)]
    exact h1.nums i (by omega)
  · have hn : Has ((dedupByKey (· >>> 1) ks).map (· >>> 1)).length (fun i ↦ ((dedupByKey (· >>> 1) ks).map (· >>> 1)).getD i 0) P.sp st2.data := by
      rw [← hlen, ← hkeys]
      intro i hi
      refine (h2.nums i hi).trans ?_
      show _ = ((List.range w).map fun i ↦ G i >>> 1).getD i 0
      rw [show halved G w i = G i >>> 1 from ite_eq_left hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi), List.getElem_map, List.getElem_range]
      rfl
    exact cont st2 w hpc2 hlen (h.path.renum h2.mid hn) (h2.mid.frame.frWord (h.lev (16, N.l) (by simp [LevN.words])) rfl (by decide)) h2.rbp h2.rax h2.r15 h2.rbx (h2.kept.1.trans hg.r10) (h2.kept.2.trans hg.rsi) hr2

/-- **A level's numbers are made**: from 4010 to 4053. -/
theorem level_head (hl : l < P.h) (hkn : Known pos l acc.2) (h : Lev' l acc σ' tp tc ts st.data) (hpc : st.pc = Host.addrOf (k + 4010)) (hr : Reaches s0 st)
    (cont : ∀ st' N, st'.pc = Host.addrOf (k + 4053) → N.l = l → LevCx own1 P N mS acc.2 (nd l) → SibAt rt S σ T pool wp tb cell sc blocks ps m0 lines own1 P mS N acc.2 σ' tp tc ts st'.data → SibRegs m0 P N (P.sp + BitVec.ofNat 64 (8 * 0)) st'.data →
      Reaches s0 st' → Go Z st') : Go Z st := by
  obtain ⟨c1, c2, c3, c4⟩ := C.h
  have hfewp := C.few; have hcp := C.cap; have hn := C.n
  have hfew := known_few hkn
  have h0 := known_pos hkn C.some
  let rs : List (BitVec 64) := [P.sp, BitVec.ofNat 64 acc.2.length, BitVec.ofNat 64 P.c]
  have hA : Mid8At m0 [] p4010 (mg m0 st.data [] rs []) := rfl
  let E := p4010.envAt k (mg m0 st.data [] rs []) st.data
  have gv : ∀ {o x : Nat}, FrWord m0 o x st.data → (NativeRustcX64.Sym.var (1000 + o)).eval E = BitVec.ofNat 64 x := fun {o x} h ↦ gfv.trans (by rw [show fv m0 st.data o = x from h.2])
  have v19 : (NativeRustcX64.Sym.var 19).eval E = BitVec.ofNat 64 acc.2.length := rfl
  have v20 : (NativeRustcX64.Sym.var 20).eval E = BitVec.ofNat 64 P.c := rfl
  have f16 := gv h.lev
  have f520 : (NativeRustcX64.Sym.var (1000 + 520)).eval E = BitVec.ofNat 64 (2 * 2 ^ P.h) := gv (h.path.word (p := (520, 2 * 2 ^ P.h)) 10 rfl)
  have f872 : (NativeRustcX64.Sym.var (1000 + 872)).eval E = BitVec.ofNat 64 (2 * 2 ^ P.h / 2 ^ P.c) := gv (h.path.word (p := (872, 2 * 2 ^ P.h / 2 ^ P.c)) 12 rfl)
  have f440 : (NativeRustcX64.Sym.var (1000 + 440)).eval E = BitVec.ofNat 64 (2 * P.n) := gv (h.path.word (p := (440, 2 * P.n)) 9 rfl)
  have p2 : 2 ^ P.h ≤ 2 ^ 39 := Nat.pow_le_pow_right (by decide) c2
  have e8 := nv_mul v19 8
  have e9 : (NativeRustcX64.Sym.bin .add .W64 (.var 18) (.bin .mul .W64 (.var 19) (.lit 8))).eval E = P.sp + BitVec.ofNat 64 (8 * acc.2.length) := pv_add (i := 0) (a := .var 18) (E := E) (p0 P.sp) e8 (by omega)
  have q := nv_eq (nv_self v19) (b := .lit 0) (y := 0) rfl (by omega) (by decide)
  refine mid_walk8 H hAr (Mid.start (L := []) (R := []) h.path.kept) hS hp q4010 hA extra_nil .nil hpc (us := [16, 520, 872, 440]) (os := []) rfl rfl (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨h.rbp, h.r8, h.r10, trivial⟩
    trivial trivial trivial ⟨trivial, trivial, trivial⟩ hr ⟨fun st' hl' _ ↦ absurd (isT q hl'.2.1.1) (by omega), fun st' hl' hr' ↦ ?_, trivial⟩
  obtain ⟨h1, hf, -⟩ := h.path.leaf (f' := recFrame) (o := 8) (lim := [(0, 568, 576), (0, 104, 112), (0, 136, 144), (0, 184, 192), (0, 48, 56), (0, 232, 240), (0, 368, 376)]) H hAr hS (by omega) hA extra_nil .nil hl' rfl (by omega) rfl rfl rfl ⟨⟨rfl, by decide⟩, ⟨rfl, by decide⟩, ⟨rfl, by decide⟩, ⟨rfl, by decide⟩, ⟨rfl, by decide⟩, ⟨rfl, by decide⟩, ⟨rfl, by decide⟩, trivial⟩ rfl
  have w1 := fr8 hA hl' (o := 560) (v := .bin .add .W64 (.var 18) (.bin .mul .W64 (.var 19) (.lit 8))) rfl
  have w2 := fr8 hA hl' (o := 96) (v := .var 19) rfl
  have w3 := fr8 hA hl' (o := 128) (v := .bin .sub .W64 (.var (1000 + 440)) (.bin .shr .W64 (.var (1000 + 440)) (.var (1000 + 16)))) rfl
  have w4 := fr8 hA hl' (o := 40) (v := .bin .and .W32 (.bin .sub .W32 (.un .trunc .W32 (.var 20)) (.var (1000 + 16))) (.lit 63)) rfl
  have w5 := fr8 hA hl' (o := 176) (v := .bin .shl .W64 (.lit 18446744073709551615) (.bin .and .W32 (.bin .sub .W32 (.un .trunc .W32 (.var 20)) (.var (1000 + 16))) (.lit 63))) rfl
  have w6 := fr8 hA hl' (o := 224) (v := .bin .sub .W64 (.var (1000 + 872)) (.bin .shr .W64 (.var (1000 + 520)) (.var (1000 + 16)))) rfl
  have w7 := fr8 hA hl' (o := 360) (v := .bin .mul .W64 (.var 19) (.lit 8)) rfl
  have w8 := hf.frWord h.lev rfl (by decide)
  let N : LevN := ⟨l, acc.2.length, (NativeRustcX64.Sym.eval E (.bin .and .W32 (.bin .sub .W32 (.un .trunc .W32 (.var 20)) (.var (1000 + 16))) (.lit 63))).toNat, (NativeRustcX64.Sym.eval E (.bin .sub .W64 (.var (1000 + 872)) (.bin .shr .W64 (.var (1000 + 520)) (.var (1000 + 16))))).toNat, (NativeRustcX64.Sym.eval E (.bin .sub .W64 (.var (1000 + 440)) (.bin .shr .W64 (.var (1000 + 440)) (.var (1000 + 16))))).toNat, (NativeRustcX64.Sym.eval E (.bin .shl .W64 (.lit 18446744073709551615) (.bin .and .W32 (.bin .sub .W32 (.un .trunc .W32 (.var 20)) (.var (1000 + 16))) (.lit 63)))).toNat, P.sp + BitVec.ofNat 64 (8 * acc.2.length)⟩
  have e3 := (nv_sub f440 (nv_shrc f440 (by omega) f16 (by omega)) (Nat.div_le_self _ _))
  have hNw : ∀ p ∈ N.words, FrWord m0 p.1 p.2 st'.data := by
    intro p hp'
    simp only [LevN.words, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact w8
    · have := w2; rwa [show NativeRustcX64.Sym.eval _ _ = _ from v19, toNat_of (by omega)] at this
    · have := w1; rwa [show NativeRustcX64.Sym.eval _ _ = _ from e9] at this
    · exact w4
    · exact w6
    · exact w3
    · exact w5
    · have := w7; rwa [show NativeRustcX64.Sym.eval _ _ = _ from e8, toNat_of (by omega), Nat.mul_comm] at this
  have hlb : N.lb = 2 * P.n - 2 * P.n / 2 ^ l := by
    show (NativeRustcX64.Sym.eval _ _).toNat = _
    rw [show NativeRustcX64.Sym.eval _ _ = _ from e3, toNat_of (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega))]
  have hmem : ∀ x ∈ acc.2, ∃ p ∈ pos, p >>> l = x := fun x hx ↦ (hkn.2 x).mp hx
  refine cont st' N hl'.2.2 rfl ?_ ⟨h1, hNw⟩ ⟨leaf_reg hl' (v := .var 18) rfl, leaf_reg hl' (v := .var 19) rfl, leaf_reg hl' (v := .var 20) rfl, (leaf_reg hl' (v := .var 18) rfl).trans (p0 P.sp), (leaf_reg hl' rfl).trans e9, (leaf_reg hl' (v := .reg .rsi) rfl).trans h.rsi⟩ hr'
  exact {
    K := rfl
    pos := h0
    few := by omega
    cap := by omega
    e := rfl
    mono := getD_lt hkn.1
    lt := fun x hx ↦ by
      obtain ⟨p, hp', rfl⟩ := hmem x hx
      have := C.lt p hp'
      have h3 : p >>> l ≤ p := Nat.shiftRight_le p l
      omega
    l := ⟨by show l < 64; omega, c3⟩
    up := fun hc ↦ by
      have hc : P.c ≤ l := hc
      obtain ⟨cN, n1, n2, n3⟩ := C.tree
      have hdv : 2 * 2 ^ P.h / 2 ^ l ≤ 2 * 2 ^ P.h / 2 ^ P.c := Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) hc) (Nat.two_pow_pos _)
      have hdu : 2 * 2 ^ P.h / 2 ^ P.c ≤ 2 * 2 ^ P.h := Nat.div_le_self _ _
      have htb : N.tb = (LevelsCx.levN P l).tb := by
        show (NativeRustcX64.Sym.eval _ _).toNat = _
        rw [show NativeRustcX64.Sym.eval _ _ = _ from nv_sub f872 (nv_shrc f520 (by omega) f16 (by omega)) hdv, toNat_of (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega))]
        rfl
      refine ⟨cN, n1, n2, n3, fun x hx ↦ ?_⟩
      obtain ⟨p, hp', rfl⟩ := hmem x hx
      rw [htb]
      exact C.up l hl hc p hp'
    down := fun hc ↦ by
      have hc : l < P.c := hc
      obtain ⟨⟨d3, d4, d5⟩, hL, hG, hgs, mono⟩ := C.loc (by omega)
      have ew := dist_eval v20 f16 c3 hc
      have hw : N.w = P.c - l := by
        show (NativeRustcX64.Sym.eval _ _).toNat = _
        rw [show NativeRustcX64.Sym.eval _ _ = _ from ew, toNat_of (by omega)]
      have hm : N.ms = 2 ^ 64 - 2 ^ N.w := by
        rw [hw]
        show (NativeRustcX64.Sym.eval _ _).toNat = _
        rw [show NativeRustcX64.Sym.eval _ _ = _ from mask_word ew (by omega), toNat_of (by have := Nat.two_pow_pos (P.c - l); omega)]
      refine ⟨⟨by omega, hm, d3, d4, d5⟩, hL, hG, hgs, mono, fun x hx ↦ ?_⟩
      obtain ⟨p, hp', rfl⟩ := hmem x hx
      obtain ⟨j, J⟩ := C.down l hc p hp'
      have a1 : N.w = (LevelsCx.levN P l).w := hw
      have a2 : N.lb = (LevelsCx.levN P l).lb := hlb
      exact ⟨j, J.lt, a1 ▸ J.eq, by rw [a1, a2]; exact J.idx, by rw [a1, a2]; exact J.at'⟩ }

/-- **The levels from `l` on.** -/
theorem levels_from (hSr0 : Sr + (recFrame + 16) ≤ S) (hmal : MallocSpec rt Sr) (hg : GrowVecsSpec rt Sr) (stop : ∀ st', StageStop (recStage k) s0 st' → Z st') {all : List (List UInt8)}
    (cont : ∀ st' σ2 tp' tc' ts' ks', st'.pc = Host.addrOf (k + 4284) → Path' recFrame [] σ2 tp' tc' ts' ks' st'.data → ts'.map (·.2) = all → reg st'.data .rbp = P.sp → reg st'.data .r15 = P.pv → reg st'.data .rbx = P.tag →
      reg st'.data .rsi = fr m0 3136 → Reaches s0 st' → Go Z st') :
    ∀ (n l : Nat) (acc : List (List UInt8) × List Nat), l + n + 1 = P.h → ((List.range' l (n + 1)).foldl (openLevel nd) acc).1 = all → Known pos l acc.2 → 0 < acc.1.length → acc.1.length ≤ 1000 * (l + 1) →
      ∀ st σ' tp tc ts, st.pc = Host.addrOf (k + 4010) → Lev' l acc σ' tp tc ts st.data → Reaches s0 st → Go Z st := by
  obtain ⟨c1, c2, c3, c4⟩ := C.h
  have hfewp := C.few; have hcp := C.cap
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro l acc hln hall hkn a0 a1 st σ' tp tc ts hpc h hr
  refine level_head H hAr hp hS C (by omega) hkn h hpc hr fun st1 N hpc1 hNl hC h1 g1 hr1 ↦ ?_
  have hne := hC.pos
  refine sibs_from H hAr hp hSr0 hmal hg hC a0 (by omega) stop (fun st2 σ2 tp2 tc2 ts2 hpc2 h2 g2 hts2 hr2 ↦ ?_) (acc.2.length - 1) 0 (by omega) st1 σ' tp tc ts hpc1 h1 g1 (by rw [h.toks, sibToks_zero, List.append_nil]) hr1
  have hacc : ts2.map (·.2) = (openLevel nd acc l).1 := by rw [hts2, sibToks_all]; rfl
  refine level_up H hAr hp hS C hkn hC.K h2 g2 hpc2 hr2 fun st3 w hpc3 hw h3 w16 b1 b2 b3 b4 b5 b6 hr3 ↦ ?_
  have h3 : Path' recFrame [] σ2 tp2 tc2 ts2 (openLevel nd acc l).2 st3.data := h3
  have hkn' := known_next (nd := nd) hkn
  have hkl := known_few hkn'
  rw [hNl] at w16
  let rs : List (BitVec 64) := [P.sp, BitVec.ofNat 64 w, P.pv, P.tag]
  have hA : Mid8At m0 [] p4003 (mg m0 st3.data [] rs []) := rfl
  let E := p4003.envAt k (mg m0 st3.data [] rs []) st3.data
  have gv : ∀ {o x : Nat}, FrWord m0 o x st3.data → (NativeRustcX64.Sym.var (1000 + o)).eval E = BitVec.ofNat 64 x := fun {o x} h ↦ gfv.trans (by rw [show fv m0 st3.data o = x from h.2])
  have i1 := nv_add (gv w16) (b := .lit 1) (y := 1) rfl
  have q := nv_eq i1 (gv (h3.word (P := P) 11 rfl)) (by omega) (by omega)
  refine mid_walk8 H hAr (Mid.start (L := []) (R := []) h3.kept) hS hp q4003 hA extra_nil .nil hpc3 (us := [16, 528]) (os := []) rfl rfl (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨b1, b2, b3, b4, trivial⟩
    trivial trivial trivial ⟨trivial, trivial, trivial⟩ hr3 ⟨fun st4 hl hr4 ↦ ?_, fun st4 hl hr4 ↦ ?_, trivial⟩
  all_goals
    have hc8 : 8 * (openLevel nd acc l).2.length ≤ P.cS := by omega
    obtain ⟨h4, hf, -⟩ := h3.leaf (f' := recFrame) (o := 8) (lim := [(0, 24, 32)]) H hAr hS hc8 hA extra_nil .nil hl rfl (by omega) rfl rfl rfl ⟨⟨rfl, by decide⟩, trivial⟩ rfl
    rw [List.range'_succ, List.foldl_cons] at hall
  · have hc := isT q hl.2.1.1
    obtain rfl : n = 0 := by omega
    exact cont st4 σ2 tp2 tc2 ts2 _ hl.2.2 h4 (hacc.trans hall) (leaf_reg hl (v := .var 18) rfl) (leaf_reg hl (v := .var 20) rfl) (leaf_reg hl (v := .var 21) rfl) ((leaf_reg hl (v := .reg .rsi) rfl).trans b6) hr4
  · have hc := isF q hl.2.1.1
    have w' := fr8 hA hl (o := 16) (v := .bin .add .W64 (.var (1000 + 16)) (.lit 1)) rfl
    rw [show NativeRustcX64.Sym.eval _ _ = _ from i1, toNat_of (by omega)] at w'
    have hlen : (openLevel nd acc l).1.length ≤ acc.1.length + acc.2.length := by
      show (acc.1 ++ List.map _ (List.filter _ acc.2)).length ≤ _
      rw [List.length_append, List.length_map]
      exact Nat.add_le_add_left (List.length_filter_le _ _) _
    have hlen0 : acc.1.length ≤ (openLevel nd acc l).1.length := by
      show _ ≤ (acc.1 ++ _).length
      rw [List.length_append]
      omega
    have hkl0 := known_few hkn
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    exact ih n' (by omega) (l + 1) (openLevel nd acc l) (by omega) hall hkn' (by omega) (by omega) st4 σ2 tp2 tc2 ts2 hl.2.2
      ⟨h4, w', hacc, leaf_reg hl (v := .var 18) rfl, (leaf_reg hl (v := .var 19) rfl).trans (by show BitVec.ofNat 64 w = _; rw [hw]; rfl), (leaf_reg hl (v := .reg .r10) rfl).trans b5, (leaf_reg hl (v := .reg .rsi) rfl).trans b6⟩ hr4

end

end

#guard_axioms levels_from

end ProverAsm.Whir.Rec.OpenFirst
