module

public import ProverX64V3Clmul.Whir.LigeroOpen.Search
public import ProverX64V3Clmul.Whir.Open.GrowVecs.Spec
import all ProverX64V3Clmul.Whir.LigeroOpen.LevelCuts
import ProverAsm.Heavy

/-!
# `LigeroWitness::open`, the loop over the tree's levels: a digest becomes a token

`t793`: the block for the digest is asked for. `t796`, `t798`: the digest is copied to it. `t805`: a full list grows. `t808`, `t709`: the block goes to the list. `put`: all of it.
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverX64V3Clmul.Whir.LigeroWitnessOpen (code)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverX64V3Clmul.Whir.Open (Has)
open ProverX64V3Clmul.Whir.Open.GrowVecs (GrowVecsSpec)
open ProverAsm.Statement.Commit (cutOf cutNodes)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Protocol LeanVM.Protocol.KeccakHash

set_option Elab.async false
set_option linter.unusedSectionVars false

public section

local notation "Ev" => Eventually (step1 Host.exe)

theorem sym805 : ("_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VechEE8grow_oneCs8ZKwes1zzDd_3std" : Label) = Runtime.VecVecU8GrowOne.entryLabel := by decide +kernel

theorem toks_snoc (ts : List (BitVec 64 × List UInt8)) (t : BitVec 64 × List UInt8) : toksO (ts ++ [t]) = toksO ts ++ [.bytes t.1 t.2.length t.2] := by unfold toksO; rw [List.map_append]; rfl

theorem hdW_old (ts : List (BitVec 64 × List UInt8)) (t : BitVec 64 × List UInt8) {j : Nat} (hj : j < 3 * ts.length) : hdW (ts ++ [t]) j = hdW ts j := by
  unfold hdW
  rw [List.getD_append _ _ _ _ (by omega)]

theorem hdW_new (ts : List (BitVec 64 × List UInt8)) (t : BitVec 64 × List UInt8) {c : Nat} (hc : c < 3) : hdW (ts ++ [t]) (3 * ts.length + c) = if c = 1 then t.1.toNat else t.2.length := by
  unfold hdW
  rw [show (3 * ts.length + c) / 3 = ts.length by omega, show (3 * ts.length + c) % 3 = c by omega, List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self]
  rfl

theorem osN_snoc (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp : BitVec 64) (qo : Obj) (tp : BitVec 64) (tc : Nat) (ts : List (BitVec 64 × List UInt8)) (t : BitVec 64 × List UInt8) :
    (listO tp tc (ts ++ [t]) :: .bytes t.1 t.2.length t.2 :: osR v ob gp gc lp qo ts).Perm (osLev v ob gp gc lp qo tp tc (ts ++ [t])) := by
  refine .cons _ ?_
  unfold osR
  rw [toks_snoc, List.append_assoc]
  exact List.perm_middle.symm

section
variable [Host] {x : Fx} {v : Vw} {ob gp lp qb tp : BitVec 64} {gc tc l K k i m : Nat} {ts : List (BitVec 64 × List UInt8)} {qo : Obj} {bp p : BitVec 64} {g : Nat → BitVec 64} {st : MachineState} {xs : List UInt8}
variable (hp : Placed code k) (hv : Ok' x v)

local notation "Os" => osLev v ob gp gc lp qo tp tc ts
local notation "At" => HAt x k
include hp hv

/-- **The block for the digest is asked for.** -/
theorem t793 {Sr : Nat} (hmal : MallocSpec x.rt Sr) (hSr : Sr + 656 ≤ x.S) (h : At c793 (blks Os) (F793 v ob gp gc lp qb tp tc ts l K Os i m bp) g st) :
    Ev (fun st' ↦ ∃ new g', At c796 new (F796 v ob gp gc lp qb tp tc ts l K Os i m bp new) g' st') st := by
  have f := h.p
  refine h.at2.walk hp w793 ⟨rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  have hrdi : (reg st1.data .rdi).toNat = 32 := by rw [show reg st1.data .rdi = _ from hl.1.regs .rdi _ r793.2]; rfl
  refine (h.malloc hv.ok hl.1 hl.2.2 (Stp := fun _ ↦ False) hmal (by rw [hv.F]; exact hSr) r793.1 hrdi (by decide) rfl (σ := []) (res := [(.rax, 67)]) (lim := []) (P' := F796 v ob gp gc lp qb tp tc ts l K Os i m bp) (hv.F.symm ▸ e793) fun d2 new' hg hp2 hs ↦ ?_).mono
    fun st2 h2 ↦ ⟨_, _, (h2.resolve_right id).choose_spec⟩
  have hk : ∀ j, j ≠ 67 → gC [] [(.rax, 67)] [] (c793.envAt k g st.data) d2 j = g j := fun j hj ↦ by
    rw [gC_gok [] [(.rax, 67)] [] _ d2 j (by simpa [exOf] using hj)]
    rfl
  have hF : F796 v ob gp gc lp qb tp tc ts l K Os i m bp new' (gC [] [(.rax, 67)] [] (c793.envAt k g st.data) d2) d2 :=
    { toFLev := f.toFLev.still hs (fun j hj ↦ hk j (by omega)) (hk 68 (by decide)), g65 := (hk 65 (by decide)).trans f.g65, g66 := (hk 66 (by decide)).trans f.g66, got := hg }
  obtain ⟨r1, r2⟩ := (gd0 hv (fun _ _ h ↦ h.toGh) : Good x k c796 new' (F796 v ob gp gc lp qb tp tc ts l K Os i m bp new')) _ _ hF hp2
  exact ⟨r1, r2, hF⟩

omit hp hv in
/-- **The digest in the new block**, after a leaf that copies it. -/
theorem copied {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {S : SState} {st1 : MachineState} (h : At A (blks (osN v ob gp gc lp qo tp tc ts (.any (p, 32)))) P g st)
    (hb : Blk (osN v ob gp gc lp qo tp tc ts (.any (p, 32))) st.data.dmem) (hm : Match (A.envAt k g st.data) S st1.data) (g67 : g 67 = p)
    (hs : Same x (blks (osN v ob gp gc lp qo tp tc ts (.any (p, 32)))) st.data.dmem st1.data.dmem (InLim (A.envAt k g st.data) [(5, 0, 32)]))
    (h4 : (A.regions g)[4]? = some (g 70, 32)) (h5 : (A.regions g)[5]? = some (g 67, 32)) (hw : ∀ j < 4, ∀ t < 8, findWrite 5 (8 * j + t) S.mem = some (.load 4 (8 * j) 8, t))
    (hx : BytesAt st.data.dmem (g 70) xs) (hl : xs.length = 32) : Blk (osN v ob gp gc lp qo tp tc ts (.bytes p 32 xs)) st1.data.dmem := by
  have mp : (p, 32) ∈ blks (osN v ob gp gc lp qo tp tc ts (.any (p, 32))) := by simp [osN, blks, Obj.any]
  have hpt : Part (p, 32) (g 67) 32 := by rw [g67]; exact Part.whole (c := (p, 32)) (show 0 < 32 by decide)
  refine Blk.mid (as := [listO tp tc ts]) (o := .any (p, 32)) (o' := .bytes p 32 xs) hb hs rfl (fun y hy ↦ offW h.hp ((blks_perm List.perm_middle _).mpr (mem_blks (List.mem_cons_of_mem _ hy))) mp (Blk.mid_ne (as := [listO tp tc ts]) hb hy) h5 hpt (Nat.le_refl _))
    ⟨by omega, fun u hu ↦ ?_⟩
  have hu : u < 32 := by omega
  have hj : u / 8 < 4 := by omega
  have ht : u % 8 < 8 := Nat.mod_lt _ (by decide)
  have h1 := HAt.wrote hm h5 (o := 8 * (u / 8)) (by omega) (hw _ hj) _ ht
  have e : 8 * (u / 8) + u % 8 = u := Nat.div_add_mod u 8
  have hmp : ∀ t < 8, (st.data.dmem.get? (g 70 + BitVec.ofNat 64 (8 * (u / 8)) + BitVec.ofNat 64 t)).isSome := fun t ht ↦ by
    rw [shift_add, hx _ (by omega)]
    rfl
  have hW : WordAt st.data.dmem (g 70 + BitVec.ofNat 64 (8 * (u / 8))) 8 ((Sym.load 4 (8 * (u / 8)) 8).eval (A.envAt k g st.data)).toNat := by
    rw [show (Sym.load 4 (8 * (u / 8)) 8).eval (A.envAt k g st.data) = _ from load_reg h4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Open.word_lt _ _)]
    exact ⟨hmp, rfl⟩
  have h2 := ChunkWalk.byte_of_word hW rfl ht
  rw [shift_add, e, hx u (by omega)] at h2
  rw [e, g67] at h1
  rw [h1, h2]

/-- **The digest is copied**: there is room in the list, or it is full; or the allocation was refused. -/
theorem t796 (ht : Tr x v) {dg : Digest256} (hsrc : Src x v lp bp m dg) (hc : ts.length < 2 ^ 50) {new : List (BitVec 64 × Nat)} (h : At c796 new (F796 v ob gp gc lp qb tp tc ts l K Os i m bp new) g st) :
    Ev (fun st' ↦ (∃ p g', (ts.length < tc ∧ At c709 (blks (osN v ob gp gc lp qo tp tc ts (.bytes p 32 (digestBytes dg)))) (F709 v ob gp gc lp qb tp tc ts l K qo i p (digestBytes dg)) g' st') ∨
      (ts.length = tc ∧ At c805 (blks (osN v ob gp gc lp qo tp tc ts (.bytes p 32 (digestBytes dg)))) (F808 v ob gp gc lp qb tp tc ts l K qo i p (digestBytes dg)) g' st')) ∨ Runtime.AllocAbort st') st := by
  have f := h.p
  refine h.at2.walk hp w796 ⟨rfl, trivial, trivial⟩ ⟨fun st1 hl ↦ .done _ (.inr (.of_raw hl.2.2.1 ?_)), fun st1 hl ↦ ?_, trivial⟩
  · rw [show reg st1.data .rdi = _ from hl.1.regs .rdi _ r796]
    show BitVec.ofNat 64 1 ≠ 0
    decide
  have hne : ¬ g 67 = 0 := isF (ev0 (.var 67)) hl.2.1.1
  obtain ⟨-, -, rfl, hn⟩ := f.got.resolve_left fun h ↦ hne h.1
  have hle := f.le
  have hdl : (digestBytes dg).length = 32 := ProverAsm.Commit.X64.Finish.length_digestBytes dg
  have hpm := osN_perm v ob gp gc lp qo tp tc ts (.any (g 67, 32))
  have h' : At c796 (blks (osN v ob gp gc lp qo tp tc ts (.any (g 67, 32)))) (F793 v ob gp gc lp qb tp tc ts l K (osN v ob gp gc lp qo tp tc ts (.any (g 67, 32))) i m bp) g st := by
    refine HAt.perm h (blks_perm hpm) fun _ ↦ { toFLev := { f.toFLev with blk := Blk.perm (os := .any (g 67, 32) :: Os) ⟨List.nodup_cons.mpr ⟨fun hm ↦ hn _ hm rfl, f.blk.nd⟩, fun o ho ↦ ?_⟩ hpm }, g65 := f.g65, g66 := f.g66 }
    rcases List.mem_cons.mp ho with rfl | ho
    · trivial
    · exact f.blk.all o ho
  have f' := h'.p
  have F8 : ∀ {st1 : MachineState}, Same x (blks (osN v ob gp gc lp qo tp tc ts (.any (g 67, 32)))) st.data.dmem st1.data.dmem (InLim (c796.envAt k g st.data) []) →
      F798 v ob gp gc lp qb tp tc ts l K qo i m bp (g 67) (gOf s796 (c796.envAt k g st.data)) st1.data := fun hs ↦
    { toFLev := f'.toFLev.still hs (fun j hj ↦ ChunkWalk.gOf_low (N := 61) (by decide) _ hj) rfl, g65 := f.g65, g66 := f.g66, g67 := rfl, g70 := ad_eval f.g65 f.g66 }
  have nxe : ∀ {A : Cut2} {g' : Nat → BitVec 64} {d : MachineData}, F798 v ob gp gc lp qb tp tc ts l K qo i m bp (g 67) g' d → nxT.eval (A.envAt k g' d) = at8 tp (3 * ts.length) := fun f2 ↦
    (gp8 f2.g40 (nv_add (gv f2.g42) (nv_mul (gv f2.g42) 2))).trans (by rw [show ts.length + ts.length * 2 = 3 * ts.length by omega])
  have htc : tc < 2 ^ 64 := by
    have : 24 * tc < 2 ^ 63 := (h.hp.size (c := (tp, 24 * tc)) (List.mem_cons_of_mem _ (by simp [osLev, blks, listO, Obj.nums]))).2.1
    omega
  rcases hsrc with ⟨hb, hm, hx⟩ | ⟨hb, hc0, hx⟩
  · have hrd : In x.Rd (bp + BitVec.ofNat 64 (32 * m)) 32 := by rw [hb]; exact ht.nodes.part (by omega) (by decide)
    have h2 := h'.to hv.ok (F798.goodT hv hrd) hv.F hl e796t fun _ hs ↦ F8 hs
    have f2 := h2.p
    have hx2 : BytesAt st1.data.dmem (gOf s796 (c796.envAt k g st.data) 70) (digestBytes dg) := fun u hu ↦ by
      rw [f2.g70, ← hx u hu]
      exact h2.hp.read hv.ok (hrd.2.2 u (by omega))
    have q := nv_not (nv_eq (E := c798t.envAt k _ st1.data) (gv f2.g42) (gv f2.g41) (by omega) htc)
    refine h2.at2.walk hp w798t ⟨trivial, trivial, trivial⟩ ⟨fun st2 hl2 ↦ .done _ (.inl ⟨_, _, .inl ⟨?_, h2.to hv.ok (F709.good hv) hv.F hl2 e798t fun _ hs ↦ ?_⟩⟩), fun st2 hl2 ↦ .done _ (.inl ⟨_, _, .inr ⟨?_, h2.to hv.ok (gd0 hv fun _ _ h ↦ h.toGh) hv.F hl2 e798t' fun _ hs ↦ ?_⟩⟩), trivial⟩
    · have := isT q hl2.2.1.1; omega
    · have hb2 := copied h2 f2.blk hl2.1 f2.g67 hs rfl rfl (w4t _ (by simp)) hx2 hdl
      exact { toLd := f2.toLd.keep' (fun j hj ↦ ChunkWalk.gOf_low (N := 54) (by decide) _ hj) hb2, toTu := f2.toTu.keep fun j _ hj ↦ hj.elim (fun hj ↦ ChunkWalk.gOf_low (N := 60) (by decide) _ hj) fun e ↦ by rw [e]; rfl
              hi := f2.hi, g60 := f2.g60, g67 := f2.g67, lt := by have := isT q hl2.2.1.1; omega, g70 := nxe f2 }
    · exact Decidable.not_not.mp (isF q hl2.2.1.1)
    · have hb2 := copied h2 f2.blk hl2.1 f2.g67 hs rfl rfl (w4t _ (by simp)) hx2 hdl
      exact { toLd := f2.toLd.keep' (fun j hj ↦ rfl) hb2, toTu := f2.toTu.keep fun _ _ _ ↦ rfl, hi := f2.hi, g60 := f2.g60, g67 := f2.g67 }
  · have hm2 : v.locO lp v.lc ∈ osN v ob gp gc lp qo tp tc ts (.any (g 67, 32)) := by simp [osN, loc_mem hc0]
    have h2 := h'.to hv.ok (F798.goodL hv hc0 hb (hx _ (f'.blk.all _ hm2)).1) hv.F hl e796l fun _ hs ↦ F8 hs
    have f2 := h2.p
    have hx2 : BytesAt st1.data.dmem (gOf s796 (c796.envAt k g st.data) 70) (digestBytes dg) := by rw [f2.g70]; exact (hx _ (f2.blk.all _ hm2)).2
    have q := nv_not (nv_eq (E := c798l.envAt k _ st1.data) (gv f2.g42) (gv f2.g41) (by omega) htc)
    refine h2.at2.walk hp w798l ⟨trivial, trivial, trivial⟩ ⟨fun st2 hl2 ↦ .done _ (.inl ⟨_, _, .inl ⟨?_, h2.to hv.ok (F709.good hv) hv.F hl2 e798l fun _ hs ↦ ?_⟩⟩), fun st2 hl2 ↦ .done _ (.inl ⟨_, _, .inr ⟨?_, h2.to hv.ok (gd0 hv fun _ _ h ↦ h.toGh) hv.F hl2 e798l' fun _ hs ↦ ?_⟩⟩), trivial⟩
    · have := isT q hl2.2.1.1; omega
    · have hb2 := copied h2 f2.blk hl2.1 f2.g67 hs rfl rfl (w4t _ (by simp)) hx2 hdl
      exact { toLd := f2.toLd.keep' (fun j hj ↦ ChunkWalk.gOf_low (N := 54) (by decide) _ hj) hb2, toTu := f2.toTu.keep fun j _ hj ↦ hj.elim (fun hj ↦ ChunkWalk.gOf_low (N := 60) (by decide) _ hj) fun e ↦ by rw [e]; rfl
              hi := f2.hi, g60 := f2.g60, g67 := f2.g67, lt := by have := isT q hl2.2.1.1; omega, g70 := nxe f2 }
    · exact Decidable.not_not.mp (isF q hl2.2.1.1)
    · have hb2 := copied h2 f2.blk hl2.1 f2.g67 hs rfl rfl (w4t _ (by simp)) hx2 hdl
      exact { toLd := f2.toLd.keep' (fun j hj ↦ rfl) hb2, toTu := f2.toTu.keep fun _ _ _ ↦ rfl, hi := f2.hi, g60 := f2.g60, g67 := f2.g67 }

/-- **The full list grows**, or its growth is refused. -/
theorem t805 {Sr : Nat} (hgr : GrowVecsSpec x.rt Sr) (hSr : Sr + 656 ≤ x.S) (hc : ts.length < 2 ^ 50) (he : ts.length = tc)
    (h : At c805 (blks (osN v ob gp gc lp qo tp tc ts (.bytes p 32 xs))) (F808 v ob gp gc lp qb tp tc ts l K qo i p xs) g st) :
    Ev (fun st' ↦ (∃ tp' tc' g', ts.length < tc' ∧ At c808 (blks (osN v ob gp gc lp qo tp' tc' ts (.bytes p 32 xs))) (F808 v ob gp gc lp qb tp' tc' ts l K qo i p xs) g' st') ∨ Runtime.AllocAbort st') st := by
  have f := h.p
  have hxo := hv.ok
  have hS : Sr + x.F ≤ x.S := by rw [hv.F]; exact hSr
  refine h.at2.walk hp w805 ⟨rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  have hsp := h.rsp hl.1 r805.1
  have hb0 : (c805.regions g)[0]? = some (g 17, 664) := rfl
  have hbE : (c805.envAt k g st.data).base 0 = g 17 := Env.base_eq hb0
  have hrdi : reg st1.data .rdi = g 17 + BitVec.ofNat 64 104 := (hl.1.regs .rdi _ r805.2).trans (eval_ptr (env := c805.envAt k g st.data) hb0 104)
  have hfb := hxo.frameB h.at2.fixed (i := 104) (by rw [hv.F]; decide)
  have hfx := hxo.fb h.at2.fixed
  have hrs := hxo.rsp
  have ha := fun q (hq : InRange (g 17 + BitVec.ofNat 64 104) 16 q) ↦ h.frame_rng hxo hsp (Sg := Sr) hS (o := 104) (n := 16) (by decide) (by rw [hv.F]; decide) hq
  let hd : VecHdr := ⟨BitVec.ofNat 64 tc, tp⟩
  have hc64 : hd.cap.toNat = tc := by show (BitVec.ofNat 64 tc).toNat = _; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have mL : (tp, 24 * tc) ∈ blks (osN v ob gp gc lp qo tp tc ts (.bytes p 32 xs)) := by simp [osN, blks, listO, Obj.nums]
  have h0 : 0 < tc := by have : 0 < 24 * tc := (h.hp.size mL).1; omega
  have hcb : hd.block 24 = [(tp, 24 * tc)] := by
    unfold VecHdr.block
    rw [hc64, ite_eq_right fun e ↦ ?_]
    rw [e] at hc64
    have : 0 = tc := hc64
    omega
  have hW := fun {w : Write} (hw : w ∈ c805.words) (h8 : w.n = 8) (hr : w.r = 0) (ho : w.off + 8 ≤ 664) (hf : ∀ i < 8, findWrite w.r (w.off + i) w805.S0.mem = none) ↦ h.known hl.1 hw h8 (b := g 17) (sz := 664) (by rw [hr]; exact hb0) ho hf
  have w41' : WordAt st1.data.dmem (g 17 + BitVec.ofNat 64 104) 8 hd.cap.toNat := by
    have := hW (w := fw 96 (.var 41)) (by decide +kernel) rfl rfl (by decide) fun i hi ↦ (w41 i hi).1
    rwa [show (fw 96 (.var 41)).v.eval (c805.envAt k g st.data) = hd.cap from f.g41] at this
  have w40' : WordAt st1.data.dmem (g 17 + BitVec.ofNat 64 104 + 8#64) 8 hd.ptr.toNat := by
    have := hW (w := fw 104 (.var 40)) (by decide +kernel) rfl rfl (by decide) fun i hi ↦ (w41 i hi).2
    rw [show (fw 104 (.var 40)).v.eval (c805.envAt k g st.data) = tp from f.g40] at this
    rw [show g 17 + BitVec.ofNat 64 104 + 8#64 = g 17 + BitVec.ofNat 64 112 from shift_add _ 104 8]
    exact this
  have hnd : ∀ y ∈ blks (.bytes p 32 xs :: osR v ob gp gc lp qo ts), y ≠ (tp, 24 * tc) := fun y hy e ↦ by
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hy
    exact f.blk.ne (o := listO tp tc ts) ho e
  refine (h.grow hxo hl.1 hl.2.2 (B := c808) (Stp := Runtime.AllocAbort) (S0 := Sr) (size := 24) (align := 8) (keep := hd.cap.toNat) hS r805.1 hrdi (by unfold NoWrap; rw [hfb.2]; have := hv.F; omega) (clim := [(0, 104, 120)]) ha
    (hd := hd) ⟨w41', w40'⟩ (C := (· = max (2 * hd.cap.toNat) 4)) (fun σ hpre _ ↦ by rw [sym805]; exact hgr σ hd st1.data ⟨hpre, by unfold Runtime.GrowFits; rw [hc64]; omega⟩) (Nat.le_refl _) hcb
    (fun c hc ↦ by rw [List.mem_singleton.mp hc]; exact mL) (kp := blks (.bytes p 32 xs :: osR v ob gp gc lp qo ts)) (fun y ↦ ?_) (h.regs.noblk rfl) rfl (σ := []) (res := []) (resM := m798) (lim := []) (hv.F.symm ▸ g805)
    (P' := fun new' g' d ↦ ∃ tp' tc', ts.length < tc' ∧ new' = blks (osN v ob gp gc lp qo tp' tc' ts (.bytes p 32 xs)) ∧ F808 v ob gp gc lp qb tp' tc' ts l K qo i p xs g' d) fun d2 h' hp2 hrv hC hlt hal hne hby hsm hs0 ↦ ?_).mono
    fun st2 h2 ↦ h2.imp_left fun ⟨new', h2⟩ ↦ ?_
  · show y ∈ blks _ ↔ y ∈ (tp, 24 * tc) :: blks _ ∧ _
    rw [List.mem_cons, List.mem_singleton]
    exact ⟨fun hy ↦ ⟨.inr hy, hnd y hy⟩, fun ⟨h1, h2⟩ ↦ h1.resolve_left h2⟩
  · rw [hc64] at hC
    have e41 : gC [] [] m798 (c805.envAt k g st.data) d2 41 = h'.cap := by
      show word d2.dmem ((c805.envAt k g st.data).base 0 + BitVec.ofNat 64 104) = _
      rw [hbE]; exact word_at hrv.1
    have e40 : gC [] [] m798 (c805.envAt k g st.data) d2 40 = h'.ptr := by
      show word d2.dmem ((c805.envAt k g st.data).base 0 + BitVec.ofNat 64 112) = _
      rw [hbE, ← shift_add _ 104 8]; exact word_at hrv.2
    have hk : ∀ j, j ≠ 40 ∧ j ≠ 41 → gC [] [] m798 (c805.envAt k g st.data) d2 j = g j := fun j hj ↦ by
      rw [gC_gok [] [] m798 _ d2 j (by simp [exOf, m798, hj.1, hj.2])]
      rfl
    have hbk : Blk (osN v ob gp gc lp qo h'.ptr h'.cap.toNat ts (.bytes p 32 xs)) d2.dmem := by
      refine ⟨List.nodup_cons.mpr ⟨fun hm ↦ hne _ hm rfl, (List.nodup_cons.mp f.blk.nd).2⟩, fun o ho ↦ ?_⟩
      rcases List.mem_cons.mp ho with rfl | ho
      · have hL := f.blk.all (listO tp tc ts) (by simp [osN])
        refine ⟨by show 8 * (3 * ts.length) ≤ 24 * h'.cap.toNat; omega, fun j hj ↦ ?_⟩
        rw [← hL.2 j hj]
        refine word_moved fun t ht ↦ ?_
        rw [shift_add, shift_add, hby _ (by rw [hc64]; omega)]
        exact hs0 _ (.inr (.inr ⟨_, mL, inRange_lt (a := tp) (by show _ < 24 * tc; omega)⟩)) noW
      · refine o.stay st.data.dmem d2.dmem (fun q hq ↦ hsm q (.inr (.inr ⟨o.b, mem_blks ho, hq⟩)) fun hW ↦ ?_) (f.blk.all o (List.mem_cons_of_mem _ ho))
        have mo : o.b ∈ blks (osN v ob gp gc lp qo tp tc ts (.bytes p 32 xs)) := mem_blks (List.mem_cons_of_mem _ ho)
        rcases hW with hW | hW | ⟨r, hr, hW⟩
        · exact noW hW
        · exact (hxo.base_off (h.hp.byte mo hq).2).1 (ha q hW).1
        · rw [List.mem_singleton.mp hr] at hW
          exact h.hp.off mo mL (hnd _ (mem_blks ho)) hq hW
    have hF : F808 v ob gp gc lp qb h'.ptr h'.cap.toNat ts l K qo i p xs (gC [] [] m798 (c805.envAt k g st.data) d2) d2 :=
      { toLv := f.toLv.keep fun j _ hj ↦ hk j (by omega)
        toLi := { g40 := e40, g41 := e41.trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]), g42 := (hk 42 (by decide)).trans f.g42, g53 := (hk 53 (by decide)).trans f.g53 }
        blk := hbk, le := by omega, toTu := f.toTu.keep fun j hj _ ↦ hk j (by omega), hi := f.hi, g60 := (hk 60 (by decide)).trans f.g60, g67 := (hk 67 (by decide)).trans f.g67 }
    obtain ⟨b1, b2⟩ := (gd0 hv (fun _ _ h ↦ h.toGh) : Good x k c808 (blks (osN v ob gp gc lp qo h'.ptr h'.cap.toNat ts (.bytes p 32 xs))) (F808 v ob gp gc lp qb h'.ptr h'.cap.toNat ts l K qo i p xs)) _ _ hF hp2
    exact ⟨b1, b2, _, _, by omega, rfl, hF⟩
  · obtain ⟨tp', tc', hlt, rfl, f2⟩ := h2.p
    exact ⟨tp', tc', _, hlt, h2.imp fun _ ↦ f2⟩

/-- **After the growth.** -/
theorem t808 (hlt : ts.length < tc) (h : At c808 (blks (osN v ob gp gc lp qo tp tc ts (.bytes p 32 xs))) (F808 v ob gp gc lp qb tp tc ts l K qo i p xs) g st) :
    Ev (fun st' ↦ ∃ g', At c709 (blks (osN v ob gp gc lp qo tp tc ts (.bytes p 32 xs))) (F709 v ob gp gc lp qb tp tc ts l K qo i p xs) g' st') st := by
  have f := h.p
  refine h.at2.walk hp w808 ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ .done _ ⟨_, h.to hv.ok (F709.good hv) hv.F hl e808 fun _ hs ↦ ?_⟩, trivial⟩
  exact { toFLev := f.toFLev.still hs (fun j hj ↦ ChunkWalk.gOf_low (N := 61) (by decide) _ hj) rfl, g67 := f.g67, lt := hlt
          g70 := (gp8 f.g40 (nv_add (gv f.g42) (nv_mul (gv f.g42) 2))).trans (by rw [show ts.length + ts.length * 2 = 3 * ts.length by omega]) }

/-- **The token is in the list.** -/
theorem t709 (hxl : xs.length = 32) (h : At c709 (blks (osN v ob gp gc lp qo tp tc ts (.bytes p 32 xs))) (F709 v ob gp gc lp qb tp tc ts l K qo i p xs) g st) :
    Ev (fun st' ↦ ∃ g', At c721 (blks (osLev v ob gp gc lp qo tp tc (ts ++ [(p, xs)]))) (FLev v ob gp gc lp qb tp tc (ts ++ [(p, xs)]) l K (osLev v ob gp gc lp qo tp tc (ts ++ [(p, xs)])) i) g' st') st := by
  have f := h.p
  have hlt := f.lt
  have mL : (listO tp tc ts) ∈ osN v ob gp gc lp qo tp tc ts (.bytes p 32 xs) := by simp [osN]
  have hsz := (h.hp.size (mem_blks mL)).2.2.2
  have hsz : tp.toNat + 24 * tc < 2 ^ 64 := hsz
  have hb4 : (c709.regions g)[4]? = some (g 70, 24) := rfl
  have hpt : Part (tp, 24 * tc) (g 70) 24 := ⟨8 * (3 * ts.length), f.g70, by show _ ≤ 24 * tc; omega, by decide⟩
  have hpm := osN_snoc v ob gp gc lp qo tp tc ts (p, xs)
  rw [show (Obj.bytes (p, xs).1 (p, xs).2.length (p, xs).2) = .bytes p 32 xs by show Obj.bytes p xs.length xs = _; rw [hxl]] at hpm
  have hpk : p.toNat < 2 ^ 64 := p.isLt
  refine h.at2.walk hp w709 ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ .done _ ?_, trivial⟩
  have hnew : ∀ c < 3, wordOf st1.data.dmem (tp + BitVec.ofNat 64 (8 * (3 * ts.length + c))) 8 = hdW (ts ++ [(p, xs)]) (3 * ts.length + c) := fun c hc ↦ by
    rw [hdW_new ts (p, xs) hc]
    have : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    rcases this with rfl | rfl | rfl
    · have := (HAt.wroteW hl.1 (o := 0) hb4 (by decide) fun i hi ↦ (m709 i hi).1).2
      rw [f.g70, shift_add] at this
      simpa [hxl] using this
    · have := (HAt.wroteW hl.1 (o := 8) hb4 (by decide) fun i hi ↦ (m709 i hi).2.1).2
      rw [f.g70, shift_add, show (Sym.var 67).eval (c709.envAt k g st.data) = p from f.g67] at this
      simpa [Nat.mul_add] using this
    · have := (HAt.wroteW hl.1 (o := 16) hb4 (by decide) fun i hi ↦ (m709 i hi).2.2).2
      rw [f.g70, shift_add] at this
      simpa [hxl, Nat.mul_add] using this
  have hmid := h.to hv.ok (P' := FLev v ob gp gc lp qb tp tc (ts ++ [(p, xs)]) l K (listO tp tc (ts ++ [(p, xs)]) :: .bytes p 32 xs :: osR v ob gp gc lp qo ts) i) (gd0 hv fun _ _ h ↦ h.toGh) hv.F hl e709 fun _ hs ↦ ?_
  · exact ⟨_, HAt.perm hmid (new' := blks (osLev v ob gp gc lp qo tp tc (ts ++ [(p, xs)]))) (show ∀ c, c ∈ blks (listO tp tc (ts ++ [(p, xs)]) :: .bytes p 32 xs :: osR v ob gp gc lp qo ts) ↔ _ from blks_perm hpm) fun f2 ↦ { f2 with blk := f2.blk.perm hpm }⟩
  · have hlo : ∀ j < 42, gOf s709 (c709.envAt k g st.data) j = g j := fun j hj ↦ ChunkWalk.gOf_low (N := 42) (by decide) _ hj
    have hhi : ∀ j, 42 < j → gOf s709 (c709.envAt k g st.data) j = g j := fun j hj ↦ by
      show ((s709.lookup j).getD (.var j)).eval _ = _
      have : s709.lookup j = none := by
        have : (j == 42) = false := by simp; omega
        simp [s709, List.lookup, this]
      rw [this]; rfl
    have hbk : Blk (listO tp tc (ts ++ [(p, xs)]) :: .bytes p 32 xs :: osR v ob gp gc lp qo ts) st1.data.dmem := by
      refine f.blk.head (o' := listO tp tc (ts ++ [(p, xs)])) hs rfl (fun y hy ↦ offW h.hp (mem_blks (List.mem_cons_of_mem _ hy)) (mem_blks mL) (f.blk.ne hy) hb4 hpt (Nat.le_refl _)) ?_
      refine ⟨by show 8 * (3 * (ts ++ [(p, xs)]).length) ≤ 24 * tc; rw [List.length_append, List.length_singleton]; omega, ?_⟩
      have hL := (f.blk.all _ mL).2
      rw [List.length_append, List.length_singleton]
      exact Has.upd (d := st.data) (d' := st1.data) (b := tp) (n := 3 * (ts.length + 1)) (F' := hdW (ts ++ [(p, xs)])) (w := 3 * ts.length) (k := 3) (W := InLim (c709.envAt k g st.data) [(4, 0, 24)])
        (by unfold NoWrap; omega) (by omega) (fun i hi hn ↦ hs _ (.inr (.inr ⟨_, mem_blks mL, inRange_lt (a := tp) (by show i < 24 * tc; omega)⟩)) hn)
        (fun q hq ↦ by
          obtain ⟨i, -, h2, rfl⟩ := Open.inLim_win hq hb4 (by unfold NoWrap; rw [f.g70, toNat_add_ofNat _ _ (by omega)]; omega) (Nat.le_refl _)
          exact ⟨i, by omega, by rw [f.g70, shift_add]⟩)
        (fun j hj hn ↦ by rw [hdW_old _ _ (by omega)]; exact hL j (by omega)) hnew
    exact { toLv := f.toLv.keep fun j _ hj ↦ hj.elim (fun hj ↦ hlo j (by omega)) fun hj ↦ hhi j hj
            toLi := { g40 := f.g40, g41 := f.g41, g42 := (nv_add (gv f.g42) (nv_lit 1)).trans (by rw [List.length_append, List.length_singleton]), g53 := f.g53 }
            blk := hbk, le := by rw [List.length_append, List.length_singleton]; omega
            toTu := f.toTu.keep fun j hj _ ↦ hhi j (by omega), hi := f.hi, g60 := f.g60 }

/-- **A node's digest becomes a token**, or an allocation is refused. -/
theorem put {Sr : Nat} (hmal : MallocSpec x.rt Sr) (hgr : GrowVecsSpec x.rt Sr) (hSr : Sr + 656 ≤ x.S) (ht : Tr x v) {dg : Digest256} (hsrc : Src x v lp bp m dg) (hc : ts.length < 2 ^ 50)
    (h : At c793 (blks Os) (F793 v ob gp gc lp qb tp tc ts l K Os i m bp) g st) :
    Ev (fun st' ↦ (∃ p tp' tc' g', At c721 (blks (osLev v ob gp gc lp qo tp' tc' (ts ++ [(p, digestBytes dg)]))) (FLev v ob gp gc lp qb tp' tc' (ts ++ [(p, digestBytes dg)]) l K (osLev v ob gp gc lp qo tp' tc' (ts ++ [(p, digestBytes dg)])) i) g' st') ∨
      Runtime.AllocAbort st') st := by
  have hdl : (digestBytes dg).length = 32 := ProverAsm.Commit.X64.Finish.length_digestBytes dg
  refine (t793 hp hv hmal hSr h).bind fun st1 ⟨new, g1, h1⟩ ↦ (t796 hp hv ht hsrc hc h1).bind fun st2 h2 ↦ ?_
  rcases h2 with ⟨p, g2, ⟨-, h2⟩ | ⟨he, h2⟩⟩ | h2
  · exact (t709 hp hv hdl h2).mono fun _ ⟨g', h⟩ ↦ .inl ⟨p, tp, tc, g', h⟩
  · refine (t805 hp hv hgr hSr hc he h2).bind fun st3 h3 ↦ ?_
    rcases h3 with ⟨tp', tc', g3, hlt, h3⟩ | h3
    · exact (t808 hp hv hlt h3).bind fun st4 ⟨g4, h4⟩ ↦ (t709 hp hv hdl h4).mono fun _ ⟨g', h⟩ ↦ .inl ⟨p, tp', tc', g', h⟩
    · exact .done _ (.inr h3)
  · exact .done _ (.inr h2)

end

end

#guard_axioms put

end ProverX64V3Clmul.Whir.LigeroOpen
