module

public import ProverX64V3Clmul.Whir.LigeroOpen.EndEdges
public import ProverX64V3Clmul.Whir.LigeroOpen.LevelFacts
public import ProverX64V3Clmul.Whir.JoinBytes.Contract
public import ProverX64V3Clmul.Whir.Open.HeapWalk.Grow
public import ProverAsm.Whir.Rec.OpenFirst.PathJoin
import all ProverX64V3Clmul.Whir.LigeroOpen.EndCuts
import ProverAsm.Heavy

/-!
# `LigeroWitness::open`: the tokens are joined

`t960`: from `c960` to `c975`, where the opening's bytes are in one new block and the tokens and their list are gone; or a refused allocation.
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverX64V3Clmul.Whir.LigeroWitnessOpen (code)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverX64V3Clmul.Whir.JoinBytes (JoinPre JoinPost JoinSpec)
open ProverAsm.Statement.Commit (off)
open ProverAsm.Statement.Commit.X64 (InRegions Regions)
open ProverAsm.Whir.Rec.OpenFirst (joinArgs join_bytes)

set_option Elab.async false
set_option linter.unusedSectionVars false

@[expose] public section

/-- **After the join**: the bytes `xs` are in the block of `jc` bytes at `jp`; `os` are the other blocks. -/
structure FZ [Kraken.Labels] (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp qb jp : BitVec 64) (jc : Nat) (xs : List UInt8) (os : List Obj) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Lo v ob gp gc lp g where
  g38 : g 38 = qb
  g51 : g 51 = BitVec.ofNat 64 jc
  g52 : g 52 = jp
  g53 : g 53 = BitVec.ofNat 64 xs.length
  blk : Blk (.bytes jp jc xs :: os) d.dmem

/-- The opening's bytes. -/
def Vw.opening (v : Vw) : List UInt8 :=
  (Id.run (LeanVM.Prover.buildTreeM (m := Id) LeanVM.Semantics.keccakF1600 v.a.N v.a.word)).openingBytes ProverX64V3Clmul.Whir.Open.rowWords v.a.qs

end

public section

local notation "Ev" => Eventually (step1 Host.exe)

theorem symJ : ("_RNvXNtNtCsgFX3jaOk65H_5alloc3vec21spec_from_iter_nestedINtB4_3VechEINtB2_18SpecFromIterNestedhINtNtNtNtCskADBYZwJmSU_4core4iter8adapters7flatten7FlattenINtNtB1z_3rev3RevINtNtB4_9into_iter8IntoIterBR_EEEE9from_iterCs1Q7I9Pn6ABD_14pcs_x86v3clmul" : Label) =
    Std.SpecFromIterNestedFromIter.entryLabel := by decide +kernel

/-- **A block given for a list of blocks**, as the join gives it. -/
theorem swapped_join [Kraken.Labels] {rt : Runtime} {Sg : Nat} {σ : RtState} {a : JoinBytes.Args} {d d' : MachineData} (h : JoinPost rt Sg σ a d d') (hlv : LiveApart σ d.dmem) (hold : ∀ c ∈ a.blocks, c ∈ σ.live) (h0 : 0 < a.bytes.length) :
    ∃ jp jc, a.bytes.length ≤ jc ∧ 0 < jc ∧ jc < 2 ^ 63 ∧ BytesAt d'.dmem jp a.bytes ∧ ProverAsm.Statement.Commit.UsizeAt d'.dmem (reg d .rdi) jc ∧ ProverAsm.Statement.Commit.UsizeAt d'.dmem (off (reg d .rdi) 8) jp.toNat ∧
      ProverAsm.Statement.Commit.UsizeAt d'.dmem (off (reg d .rdi) 16) a.bytes.length ∧ Swapped rt Sg σ (fun q ↦ InRange (reg d .rdi) 24 q ∨ InRange (reg d .rsi) 96 q) a.blocks (jp, jc) d d' := by
  obtain ⟨σ', jp, jc, hpost, hno, ⟨u0, u1, u2, hle, hlt, -, -, hby⟩, hlive, hhand, hdf⟩ := h
  have hj : 0 < jc := by omega
  have e : (if jc = 0 then [] else [(jp, jc)]) = [(jp, jc)] := ite_eq_right (by omega)
  rw [e] at hlive hhand
  have hH := hhand _ (List.mem_singleton_self _)
  have hpost' : RtPostRel rt Sg σ σ' (fun q ↦ (InRange (reg d .rdi) 24 q ∨ InRange (reg d .rsi) 96 q) ∨ InRegions a.blocks q) (InRegions a.blocks) d d' := by
    rw [show (fun q ↦ (InRange (reg d .rdi) 24 q ∨ InRange (reg d .rsi) 96 q) ∨ InRegions a.blocks q) = fun q ↦ InRange (reg d .rdi) 24 q ∨ InRange (reg d .rsi) 96 q ∨ InRegions a.blocks q from funext fun _ ↦ propext or_assoc]
    exact hpost
  refine ⟨jp, jc, hle, hj, hlt, hby, u0, u1, u2, σ', hpost', fun q hq ↦ ?_, hlive, fun q hq ↦ ?_, fun ⟨hc, hnc⟩ ↦ ?_, hdf⟩
  · rcases hpost.2.2.2.2.1 q hq with h | h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact absurd hq (hno q (.inl h))
    · exact absurd hq (hno q (.inr h))
    · exact .inr (.inr h)
  · obtain ⟨i, hi, rfl⟩ := exists_off (b := (jp, jc)) hq
    exact (hH.2.2 i hi).1
  · have hm := hlv.2.2 _ hc
    have h1 : 0 < jc := hj
    rcases (hH.2.2 0 h1).1 with h | h | ⟨c, hb, h⟩
    · exact hlv.1 _ hc 0 h1 h
    · have := hm.1 0 h1; rw [Option.isNone_iff_eq_none.mp h] at this; cases this
    · exact live_not_both hlv hc (hold c hb) (fun e ↦ hnc (e ▸ hb)) (inRange_lt (a := jp) h1) h

/-- The join's blocks: the list's and the tokens'. -/
theorem join_blocks' {tp : BitVec 64} {tc : Nat} {ts : List (BitVec 64 × List UInt8)} (h0 : 0 < tc) (h1 : tc < 2 ^ 64) (hb : ∀ t ∈ ts, 0 < t.2.length ∧ t.2.length < 2 ^ 63) :
    (joinArgs tp tc ts).blocks = (tp, 24 * tc) :: ts.map fun t ↦ (t.1, t.2.length) := by
  have tn : ∀ {n : Nat}, n < 2 ^ 64 → (BitVec.ofNat 64 n).toNat = n := fun h ↦ by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h
  have nz : ∀ {n : Nat}, 0 < n → n < 2 ^ 64 → BitVec.ofNat 64 n ≠ 0 := fun h h' e ↦ by
    have := congrArg BitVec.toNat e
    rw [tn h'] at this
    have h2 : (0 : BitVec 64).toNat = 0 := rfl
    omega
  unfold JoinBytes.Args.blocks joinArgs ProverAsm.Statement.TranscriptTier.VecHdr.block
  simp only
  rw [ite_eq_right (nz h0 h1), tn h1, List.singleton_append]
  congr 1
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have ht := hb t List.mem_cons_self
    rw [List.map_cons, List.flatMap_cons, List.map_cons, ih fun x hx ↦ hb x (List.mem_cons_of_mem _ hx)]
    simp only
    rw [ite_eq_right (nz ht.1 (by omega)), tn (by omega), Nat.one_mul, List.singleton_append]

section
variable [Host] {x : Fx} {v : Vw} {ob gp lp qb tp : BitVec 64} {gc tc k : Nat} {ts : List (BitVec 64 × List UInt8)} {g : Nat → BitVec 64} {st : MachineState}
variable (hp : Placed code k) (hv : Ok' x v)

local notation "At" => HAt x k
/-- The blocks that the join leaves. -/
@[expose] def osJ (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp qb : BitVec 64) : List Obj := .any (qb, 8 * v.nq) :: (v.locs lp ++ osG v ob gp gc)

include hp hv

/-- **The tokens are joined.** -/
theorem t960 {Sr kj : Nat} (hj : JoinSpec kj x.rt Sr) (hSr : Sr + 656 ≤ x.S) (h : At c960 (blks (listO tp tc ts :: (toksO ts ++ osJ v ob gp gc lp qb))) (F960 v ob gp gc lp qb tp tc ts) g st) :
    Ev (fun st' ↦ (∃ jp jc g', v.opening.length ≤ jc ∧ 0 < jc ∧ jc < 2 ^ 63 ∧ At c975 (blks (.bytes jp jc v.opening :: osJ v ob gp gc lp qb)) (FZ v ob gp gc lp qb jp jc v.opening (osJ v ob gp gc lp qb)) g' st') ∨ Runtime.AllocAbort st') st := by
  have f := h.p
  have hxo := hv.ok
  have hS : Sr + x.F ≤ x.S := by rw [hv.F]; exact hSr
  refine h.at2.walk hp w960 ⟨rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  have hsp := h.rsp hl.1 r960.1
  have hb0 : (c960.regions g)[0]? = some (g 17, 664) := rfl
  have hbE : (c960.envAt k g st.data).base 0 = g 17 := Env.base_eq hb0
  have hrdi : reg st1.data .rdi = g 17 + BitVec.ofNat 64 360 := (hl.1.regs .rdi _ r960.2.1).trans (eval_ptr (env := c960.envAt k g st.data) hb0 360)
  have hrsi : reg st1.data .rsi = g 17 + BitVec.ofNat 64 384 := (hl.1.regs .rsi _ r960.2.2).trans (eval_ptr (env := c960.envAt k g st.data) hb0 384)
  obtain ⟨hp1, hs1⟩ := h.leaf hxo hl.1 (lim := []) (by rw [hv.F]; decide +kernel) fun _ h ↦ absurd h List.not_mem_nil
  obtain ⟨⟨σr, hh⟩, hdf⟩ := id hp1
  obtain ⟨c1, c2⟩ := hxo.callee hsp hS hh hdf
  have hfr := fun q hq ↦ h.frame_rng hxo hsp hS (o := 360) (n := 24) (by decide) (by rw [hv.F]; decide) (q := q) hq
  have hfi := fun q hq ↦ h.frame_rng hxo hsp hS (o := 384) (n := 96) (by decide) (by rw [hv.F]; decide) (q := q) hq
  obtain ⟨rm, rR⟩ := h.frame_reg hxo hh hdf hsp hS (o := 360) (n := 24) (by decide) (by rw [hv.F]; decide) (by decide)
  obtain ⟨im, iR⟩ := h.frame_reg hxo hh hdf hsp hS (o := 384) (n := 96) (by decide) (by rw [hv.F]; decide) (by decide)
  have mL : (tp, 24 * tc) ∈ blks (listO tp tc ts :: (toksO ts ++ osJ v ob gp gc lp qb)) := by simp [blks, listO, Obj.nums]
  have zL := h.hp.size mL
  have zL : 0 < 24 * tc ∧ 24 * tc < 2 ^ 63 ∧ tp ≠ 0 ∧ tp.toNat + 24 * tc < 2 ^ 64 := zL
  have hL := f.blk.all (listO tp tc ts) List.mem_cons_self
  have hle : 8 * (3 * ts.length) ≤ 24 * tc := hL.1
  have mT : ∀ i (hi : i < ts.length), (Obj.bytes ts[i].1 ts[i].2.length ts[i].2) ∈ listO tp tc ts :: (toksO ts ++ osJ v ob gp gc lp qb) := fun i hi ↦
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem (f := fun t ↦ Obj.bytes t.1 t.2.length t.2) (List.getElem_mem hi)))
  have zT : ∀ i (hi : i < ts.length), 0 < ts[i].2.length ∧ ts[i].2.length < 2 ^ 63 ∧ ts[i].1 ≠ 0 := fun i hi ↦ by
    have := h.hp.size (mem_blks (mT i hi))
    exact ⟨this.1, this.2.1, this.2.2.1⟩
  have hb64 : ∀ {n : Nat}, n < 2 ^ 64 → (BitVec.ofNat 64 n).toNat = n := fun h ↦ by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h
  have hblk : (joinArgs tp tc ts).blocks = blks (listO tp tc ts :: toksO ts) := by
    have hb : ∀ t ∈ ts, 0 < t.2.length ∧ t.2.length < 2 ^ 63 := fun t ht ↦ by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      exact ⟨(zT i hi).1, (zT i hi).2.1⟩
    rw [join_blocks' (tp := tp) (show 0 < tc by omega) (show tc < 2 ^ 64 by omega) hb]
    simp [blks, listO, toksO, Obj.nums, Obj.bytes]
  have hbts : (joinArgs tp tc ts).bytes = v.opening := by
    rw [join_bytes, ← List.map_reverse, ← List.flatMap_def]
    exact f.opening
  have hsub : ∀ c ∈ (joinArgs tp tc ts).blocks, c ∈ blks (listO tp tc ts :: (toksO ts ++ osJ v ob gp gc lp qb)) := fun c hc ↦ by
    rw [hblk] at hc
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hc
    exact mem_blks ((List.mem_cons.mp ho).elim (fun e ↦ e ▸ List.mem_cons_self) fun ho ↦ List.mem_cons_of_mem _ (List.mem_append_left _ ho))
  have hw := fun {o : Nat} {s : Sym} (ho : o + 8 ≤ 664) (hf : ∀ t < 8, findWrite 0 (o + t) w960.S0.mem = some (s, t)) ↦ HAt.wroteW hl.1 (r := 0) (o := o) (b := g 17) (sz := 664) hb0 ho hf
  have e40 : (Sym.var 40).eval (c960.envAt k g st.data) = tp := f.g40
  have eT : teS.eval (c960.envAt k g st.data) = tp + BitVec.ofNat 64 (24 * ts.length) :=
    (gp8 f.g40 (nv_add (gv f.g42) (nv_mul (gv f.g42) 2))).trans (by rw [show 8 * (ts.length + ts.length * 2) = 24 * ts.length by omega])
  have hlst : ∀ i < ts.length, ∀ c < 3, WordAt st1.data.dmem (tp + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 (8 * c)) 8 (hdW ts (3 * i + c)) := fun i hi c hc ↦ by
    have hin : ∀ t < 8, InRange tp (24 * tc) (tp + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 (8 * c) + BitVec.ofNat 64 t) := fun t ht ↦ by
      rw [shift_add, shift_add]; exact inRange_lt (by omega)
    refine ⟨fun t ht ↦ (hp1.byte mL (hin t ht)).1, ?_⟩
    rw [show hdW ts (3 * i + c) = _ from (hL.2 (3 * i + c) (by show 3 * i + c < 3 * ts.length; omega)).symm]
    refine word_moved fun t ht ↦ ?_
    rw [hs1 _ (.inr (.inr ⟨_, mL, hin t ht⟩)) noW, shift_add tp (24 * i) (8 * c), show 24 * i + 8 * c = 8 * (3 * i + c) by omega]
  have hhd : ∀ i (hi : i < ts.length) c, c < 3 → hdW ts (3 * i + c) = if c = 1 then ts[i].1.toNat else ts[i].2.length := fun i hi c hc ↦ by
    unfold hdW
    rw [show (3 * i + c) / 3 = i by omega, show (3 * i + c) % 3 = c by omega, List.getD_eq_getElem _ _ hi]
  have hreg : Regions σr st1.data Sr ([(g 17 + BitVec.ofNat 64 360, 24), (g 17 + BitVec.ofNat 64 384, 96)] ++ (joinArgs tp tc ts).blocks) := by
    have hbo : ∀ {c}, c ∈ (joinArgs tp tc ts).blocks → ∀ q, InRange c.1 c.2 q → ¬ scratchRet x.m0 x.S q := fun hc q hq ↦ hxo.live_off hp1 (.inr (.inr ⟨_, hsub _ hc, hq⟩))
    have hfx := hxo.fb h.at2.fixed
    have hrs := hxo.rsp
    have hF := hv.F
    have hfb1 := (hxo.frameB h.at2.fixed (i := 360) (by rw [hv.F]; decide)).2
    have hfb2 := (hxo.frameB h.at2.fixed (i := 384) (by rw [hv.F]; decide)).2
    have hfa : ∀ {o n : Nat}, 0 < n → (∀ q, InRange (g 17 + BitVec.ofNat 64 o) n q → InLim (c960.envAt k g st.data) [(0, o, o + n)] q) → (∀ i < n, x.Fr (g 17 + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) → ∀ c ∈ (joinArgs tp tc ts).blocks,
        Apart (g 17 + BitVec.ofNat 64 o) n c.1 c.2 := fun {o n} h0 _ hfr' c hc ↦
      ChunkWalk.apart_of h0 (h.hp.size (hsub c hc)).1 fun i hi j hj e ↦ hbo hc _ (inRange_lt hj) (e ▸ hxo.fr (hfr' i hi))
    have hfrm : ∀ {o n : Nat}, o + n ≤ 656 → ∀ i < n, x.Fr (g 17 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun ho i hi ↦ by rw [shift_add]; exact (hxo.frameB h.at2.fixed (by rw [hv.F]; omega)).1
    refine ⟨fun r hr ↦ ?_, ?_⟩
    · rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact rR.1 _ (List.mem_singleton_self _)
        · rw [List.mem_singleton.mp hr]; exact iR.1 _ (List.mem_singleton_self _)
      · have hm := hh.mem_live (hsub r hr)
        have hz := h.hp.size (hsub r hr)
        refine ⟨⟨hp1.noWrap (hsub r hr), ChunkWalk.apart_of hz.1 (by omega) fun i hi j hj e ↦ hbo hr _ (inRange_lt hi) ((hxo.low hsp hS).2 (by rw [e]; exact inRange_lt hj))⟩, fun i hi ↦ hh.rtAt.2.1.1 r hm i hi, hh.rtAt.2.2.2.1 r hm⟩
    · refine List.pairwise_append.mpr ⟨List.pairwise_pair.mpr (by unfold Apart; rw [hfb1, hfb2]; omega), ?_, fun a ha c hc ↦ ?_⟩
      · rw [hblk]
        have hnd := f.blk.nd
        have hnd' : (blks (listO tp tc ts :: toksO ts)).Nodup := by
          refine hnd.sublist ?_
          unfold blks
          exact List.Sublist.map _ (.cons_cons _ (List.sublist_append_left _ _))
        refine hnd'.imp_of_mem fun {a b} ha hb hne ↦ ?_
        have ha' := hsub a (hblk ▸ ha)
        have hb' := hsub b (hblk ▸ hb)
        exact h.hp.apart ha' hb' hne (Part.whole (h.hp.size ha').1) (Part.whole (h.hp.size hb').1)
      · rcases List.mem_cons.mp ha with rfl | ha
        · exact hfa (by decide) (fun q hq ↦ (hfr q hq).2.2) (hfrm (by decide)) c hc
        · rw [List.mem_singleton.mp ha]
          exact hfa (by decide) (fun q hq ↦ (hfi q hq).2.2) (hfrm (by decide)) c hc
  have hpre : JoinPre x.rt Sr σr (joinArgs tp tc ts) st1.data := by
    have wi := fun {o n : Nat} (h : WordAt st1.data.dmem (g 17 + BitVec.ofNat 64 (384 + o)) 8 n) ↦ (by rw [hrsi, off, shift_add]; exact h : WordAt st1.data.dmem (off (reg st1.data .rsi) o) 8 n)
    refine { rt := c1, rule := c2, result := by rw [hrdi]; exact rm, iter := by rw [hrsi]; exact im, buf := ?_, next := ?_, cap := ?_, stop := ?_, front := ?_, back := ?_, bufNZ := zL.2.2.1, len := ?_, toks := fun i hi ↦ ?_
             live := fun b hb ↦ hh.mem_live (hsub b hb), some := ⟨?_, fun t ht ↦ ?_⟩, few := ?_, apart := by rw [hrdi, hrsi]; exact hreg }
    · rw [hrsi]; have := hw (by decide) fun t ht ↦ (k960 t ht).1; rwa [e40] at this
    · refine wi (o := 8) ?_; have := hw (by decide) fun t ht ↦ (k960 t ht).2.1; rwa [e40] at this
    · refine wi (o := 16) ?_; have := hw (by decide) fun t ht ↦ (k960 t ht).2.2.1; rwa [show (Sym.var 41).eval (c960.envAt k g st.data) = _ from f.g41] at this
    · refine wi (o := 24) ?_
      have := hw (by decide) fun t ht ↦ (k960 t ht).2.2.2.1
      rw [eT] at this
      rw [show (joinArgs tp tc ts).toks.length = ts.length from List.length_map ..]
      exact this
    · exact wi (o := 32) (hw (by decide) fun t ht ↦ (k960 t ht).2.2.2.2.1)
    · exact wi (o := 64) (hw (by decide) fun t ht ↦ (k960 t ht).2.2.2.2.2)
    · show (ts.map _).length ≤ (BitVec.ofNat 64 tc).toNat
      rw [List.length_map, hb64 (by omega)]; omega
    · have hi' : i < ts.length := by simpa [joinArgs] using hi
      have e : (joinArgs tp tc ts).toks[i] = (⟨BitVec.ofNat 64 ts[i].2.length, ts[i].1⟩, ts[i].2) := List.getElem_map _
      obtain ⟨z1, z2, z3⟩ := zT i hi'
      rw [e]
      have hc : (BitVec.ofNat 64 ts[i].2.length).toNat = ts[i].2.length := hb64 (by omega)
      have w0 := hlst i hi' 0 (by decide)
      have w1 := hlst i hi' 1 (by decide)
      have w2 := hlst i hi' 2 (by decide)
      rw [hhd i hi' _ (by decide)] at w0 w1 w2
      refine ⟨⟨?_, ?_, ?_, by rw [hc]⟩, z3, by show (BitVec.ofNat 64 _).toNat < _; rw [hc]; exact z2, ?_⟩
      · show WordAt _ (tp + BitVec.ofNat 64 (24 * i)) 8 (BitVec.ofNat 64 ts[i].2.length).toNat
        rw [hc]; simpa using w0
      · exact w1
      · exact w2
      · exact (Obj.stay _ st.data.dmem st1.data.dmem (fun q hq ↦ hs1 q (.inr (.inr ⟨_, mem_blks (mT i hi'), hq⟩)) noW) (f.blk.all _ (mT i hi'))).2
    · intro e
      exact f.some.1 (List.map_eq_nil_iff.mp e)
    · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
      exact f.some.2 t' ht'
    · rw [join_bytes, ← List.map_reverse, ← List.flatMap_def]
      have : (ts.reverse.flatMap (·.2)).length = (ts.flatMap (·.2)).length := by simp [List.length_flatMap]
      rw [this]; exact f.few
  have h0b : 0 < (joinArgs tp tc ts).bytes.length := by
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ f.some.1
    rw [join_bytes, List.length_flatten]
    have h1 := f.some.2 t ht
    have h2 : t.2.length ∈ ((ts.map (·.2)).reverse.map List.length) := List.mem_map_of_mem (List.mem_reverse.mpr (List.mem_map_of_mem ht))
    have := List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ h2
    omega
  have hkp : ∀ y, y ∈ blks (osJ v ob gp gc lp qb) ↔ y ∈ blks (listO tp tc ts :: (toksO ts ++ osJ v ob gp gc lp qb)) ∧ y ∉ (joinArgs tp tc ts).blocks := fun y ↦ by
    rw [hblk]
    have e : blks (listO tp tc ts :: (toksO ts ++ osJ v ob gp gc lp qb)) = blks (listO tp tc ts :: toksO ts) ++ blks (osJ v ob gp gc lp qb) := by simp [blks]
    have hnd : (blks (listO tp tc ts :: (toksO ts ++ osJ v ob gp gc lp qb))).Nodup := f.blk.nd
    rw [e] at hnd
    rw [e, List.mem_append]
    exact ⟨fun hy ↦ ⟨.inr hy, fun hy' ↦ (List.nodup_append.mp hnd).2.2 y hy' y hy rfl⟩, fun ⟨h1, h2⟩ ↦ h1.resolve_left h2⟩
  refine (h.call hxo hl.1 (l := Std.SpecFromIterNestedFromIter.entryLabel) (by rw [← symJ]; exact hl.2.2) (B := c975) (Stp := Runtime.AllocAbort) (Pc := fun m ↦ m = st1.data) (Qc := fun m m' ↦ m = st1.data ∧ JoinPost x.rt Sr σr (joinArgs tp tc ts) m m')
    (fun m hm ↦ by subst hm; exact (hj.orAbort σr _ _ hpre).mono fun _ h ↦ h.imp_left fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, rfl, h3⟩) rfl rfl (σ := []) (res := []) (resM := m960) (lim := []) (clim := [(0, 360, 384), (0, 384, 480)]) (hv.F.symm ▸ e960)
    (kp := blks (osJ v ob gp gc lp qb)) (fun c hc ↦ ((hkp c).mp hc).1) (h.regs.noblk rfl)
    (W := fun q ↦ (InRange (reg st1.data .rdi) 24 q ∨ InRange (reg st1.data .rsi) 96 q) ∨ InRegions (joinArgs tp tc ts).blocks q) (fun q hq ↦ ?_)
    (P' := fun new g' d ↦ ∃ jp jc, v.opening.length ≤ jc ∧ 0 < jc ∧ jc < 2 ^ 63 ∧ new = blks (.bytes jp jc v.opening :: osJ v ob gp gc lp qb) ∧ FZ v ob gp gc lp qb jp jc v.opening (osJ v ob gp gc lp qb) g' d) fun d2 hq ↦ ?_).mono
    fun st2 h2 ↦ h2.imp_left fun ⟨_, h2⟩ ↦ ?_
  · rcases hq with (hq | hq) | ⟨c, hc, hq⟩
    · rw [hrdi] at hq
      obtain ⟨r, hr, h'⟩ := (hfr q hq).2.2
      exact .inl ⟨r, by rw [List.mem_singleton.mp hr]; exact List.mem_cons_self, h'⟩
    · rw [hrsi] at hq
      obtain ⟨r, hr, h'⟩ := (hfi q hq).2.2
      exact .inl ⟨r, by rw [List.mem_singleton.mp hr]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _), h'⟩
    · have hbf := hxo.base_off (h.hp.byte (hsub c hc) hq).2
      refine .inr ⟨fun hf ↦ hbf.1 (.inl (hxo.fr hf)), hbf.2, fun r b n hr hb hq' ↦ ?_⟩
      rcases h.regs.get r b n hr hb with ⟨-, -, -, -, hR⟩ | ⟨hbn, -⟩
      · obtain ⟨j, hj', rfl⟩ := exists_off (b := (b, n)) hq'
        exact hbf.2 (hR j hj')
      · exact absurd hbn List.not_mem_nil
  · obtain ⟨jp, jc, hjl, hj0, hjt, hby, u0, u1, u2, hsw⟩ := swapped_join hq.2 hh.rtAt.2.1 (fun c hc ↦ hh.mem_live (hsub c hc)) h0b
    rw [hrdi] at u0 u1 u2
    rw [hbts] at hjl hby u2
    obtain ⟨hE, hne⟩ := Eff.swap hxo hsp hS hh hdf hsw hsub hkp fun q hq ↦ hq.elim (fun hq ↦ (hfr q (hrdi ▸ hq)).1) fun hq ↦ (hfi q (hrsi ▸ hq)).1
    refine ⟨_, hE, ?_⟩
    have w : ∀ {o n : Nat}, ProverAsm.Statement.Commit.UsizeAt d2.dmem (g 17 + BitVec.ofNat 64 o) n → word d2.dmem ((c960.envAt k g st.data).base 0 + BitVec.ofNat 64 o) = BitVec.ofNat 64 n := fun {o n} h ↦ by
      rw [hbE]; exact word_at (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.1]; exact ProverAsm.Bus.X64.wordAt_of_usizeAt h)
    have hk : ∀ j, j < 51 → gC [] [] m960 (c960.envAt k g st.data) d2 j = g j := fun j hj ↦ by
      rw [gC_gok [] [] m960 _ d2 j (by have : j ≠ 51 ∧ j ≠ 52 ∧ j ≠ 53 := by omega
                                       simp [exOf, m960, this.1, this.2.1, this.2.2])]
      rfl
    have hF : FZ v ob gp gc lp qb jp jc v.opening (osJ v ob gp gc lp qb) (gC [] [] m960 (c960.envAt k g st.data) d2) d2 :=
      { toGh := f.toGh.keep fun j hj ↦ hk j (by omega)
        g30 := (hk _ (by decide)).trans f.g30, g32 := (hk _ (by decide)).trans f.g32, g33 := (hk _ (by decide)).trans f.g33, g34 := (hk _ (by decide)).trans f.g34, g35 := (hk _ (by decide)).trans f.g35
        g45 := (hk _ (by decide)).trans f.g45, g36 := (hk _ (by decide)).trans f.g36, g37 := (hk _ (by decide)).trans f.g37, g43 := (hk _ (by decide)).trans f.g43, g44 := (hk _ (by decide)).trans f.g44
        g38 := (hk _ (by decide)).trans f.g38, g51 := w (o := 360) u0
        g52 := (w (o := 368) (by have := u1; rw [off, shift_add] at this; exact this)).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
        g53 := w (o := 376) (by have := u2; rw [off, shift_add] at this; exact this)
        blk := by
          refine ⟨List.nodup_cons.mpr ⟨fun hm ↦ hne _ hm rfl, ?_⟩, fun o ho ↦ ?_⟩
          · refine f.blk.nd.sublist ?_
            unfold blks
            exact List.Sublist.map _ (.cons _ (List.sublist_append_right _ _))
          · rcases List.mem_cons.mp ho with rfl | ho
            · exact ⟨hjl, hby⟩
            · have mo := mem_blks ho
              refine o.stay st.data.dmem d2.dmem (fun q hq ↦ ?_) (f.blk.all o (List.mem_cons_of_mem _ (List.mem_append_right _ ho)))
              have mo' := ((hkp _).mp mo)
              refine (hE.same q (.inr (.inr (.inr ⟨_, mo, hq⟩))) fun hW ↦ ?_).trans (hs1 q (.inr (.inr ⟨_, mo'.1, hq⟩)) noW)
              rcases hW with (hW | hW) | ⟨c, hc, hW⟩
              · exact (hxo.base_off (h.hp.byte mo'.1 hq).2).1 (hfr q (hrdi ▸ hW)).1
              · exact (hxo.base_off (h.hp.byte mo'.1 hq).2).1 (hfi q (hrsi ▸ hW)).1
              · exact h.hp.off mo'.1 (hsub c hc) (fun e ↦ mo'.2 (e ▸ hc)) hq hW }
    obtain ⟨b1, b2⟩ := (gd0 hv (fun _ _ h ↦ h.toGh) : Good x k c975 (blks (.bytes jp jc v.opening :: osJ v ob gp gc lp qb)) (FZ v ob gp gc lp qb jp jc v.opening (osJ v ob gp gc lp qb))) _ _ hF hE.hp
    exact ⟨b1, b2, fun _ ↦ ⟨jp, jc, hjl, hj0, hjt, rfl, hF⟩⟩
  · obtain ⟨jp, jc, a1, a2, a3, rfl, f2⟩ := h2.p
    exact ⟨jp, jc, _, a1, a2, a3, h2.imp fun _ ↦ f2⟩

end

end

#guard_axioms t960

end ProverX64V3Clmul.Whir.LigeroOpen
