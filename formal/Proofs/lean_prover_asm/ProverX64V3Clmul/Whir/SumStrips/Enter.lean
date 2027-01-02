module

public import ProverX64V3Clmul.Whir.SumStrips.Vec

/-!
# The sparse transform's second pass: from the entry to the two buffers

- `atE`: the claim's entry is at the cut `cE`. `toBufs`: two allocations and their zero loops, up to the cut `cC`, or a stop. `toStrips`: the loop over the strips.
-/

namespace ProverX64V3Clmul.Whir.SumStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (noH toNat_ofNat_of toNat_off ofNat_inj conds_mem ev_eq ev_ult ev_ptr wordAt_of words_ok)
open ProverX64V3Clmul.Whir.RunReplica (reg_sub noOwn at_of sCut)

public section

variable {A : SumAt} {D : SumData} {c : Claim} {m : MachineData} {S : Nat} {bs : List (BitVec 64 × Nat)} {d : DataMem}

/-- **What the ghosts say of a claim**: its range. -/
structure Arg (c : Claim) (g : Nat → BitVec 64) : Prop where
  g3 : g 3 = BitVec.ofNat 64 c.stop
  g4 : g 4 = BitVec.ofNat 64 c.start

/-- And its two buffers. -/
structure Buf (c : Claim) (b1 b2 : BitVec 64 × Nat) (g : Nat → BitVec 64) : Prop extends Arg c g where
  g40 : g 40 = b1.1
  g41 : g 41 = b2.1

theorem Arg.of {g g' : Nat → BitVec 64} (h : Arg c g) (e : ∀ i < 40, g' i = g i) : Arg c g' := ⟨(e 3 (by decide)).trans h.g3, (e 4 (by decide)).trans h.g4⟩
theorem Buf.of {b1 b2 : BitVec 64 × Nat} {g g' : Nat → BitVec 64} (h : Buf c b1 b2 g) (e : ∀ i < 50, g' i = g i) : Buf c b1 b2 g' :=
  ⟨h.toArg.of fun i hi ↦ e i (by omega), (e 40 (by decide)).trans h.g40, (e 41 (by decide)).trans h.g41⟩

section
variable [Host] {rt : Runtime} {ids : Prop} {tb : BitVec 64} {k n : Nat} {stop : MachineState → Prop} {End : List (BitVec 64 × Nat) → MachineState → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **The same place with other values and another return address.** -/
theorem reRet {x : Fx} {B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} (hA : At2 k x.m0 L.F (x.Out L.F) noH B P g st) {regs : List (Reg64 × Sym)} {r : Nat}
    (hw : B.words.all (fun w ↦ flat w.v) = true) (hln : ∀ p ∈ B.labels, B.labels.lookup p.1 = some p.2) (hal : B.aliases = []) (hbd : B.bounds = []) (hv : B.vregs = [])
    (hfl : regs.all (fun p ↦ flat p.2) = true) (hr : ∀ p ∈ regs, st.data.regs.get64 p.1 = p.2.eval (B.envAt k g st.data)) :
    At2 k x.m0 L.F (x.Out L.F) noH { B with regs := regs, ret := r } P g st := by
  have hev : ∀ {s : Sym}, flat s = true → s.eval (({ B with regs := regs, ret := r } : Cut2).envAt k g st.data) = s.eval (B.envAt k g st.data) := fun hs ↦
    flat_eval (e := ({ B with regs := regs, ret := r } : Cut2).envAt k g st.data) (e' := B.envAt k g st.data) rfl rfl hs
  exact { hA with
    wf := ⟨hA.wf.noWrap, hA.wf.mapped, hA.wf.disjointOf⟩
    m := Cut2.match_of (c := { B with regs := regs, ret := r }) (fun p hp ↦ (hr p hp).trans (hev (List.all_eq_true.mp hfl p hp)).symm)
      (fun w hw' i hi ↦ (hA.m.known w hw' i hi).trans (congrArg (fun v ↦ some (byteOf v i)) (hev (List.all_eq_true.mp hw w hw')).symm))
      (fun p hp ↦ hA.m.labels p.1 p.2 (hln p hp)) (fun p hp ↦ by rw [show ({ B with regs := regs, ret := r } : Cut2).aliases = [] from hal] at hp; cases hp)
      (fun p hp ↦ by rw [show ({ B with regs := regs, ret := r } : Cut2).vregs = [] from hv] at hp; cases hp)
      (fun p hp ↦ by rw [show ({ B with regs := regs, ret := r } : Cut2).bounds = [] from hbd] at hp; cases hp) }

/-- A claim starts a segment without blocks. -/
theorem sg0 (hcl : Clm A D c m S) : Sg A D c m S [] m.dmem where
  fix := fun _ _ ↦ rfl
  stk := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := byteOfRange (by have := hcl.stk.1; have := hcl.stk.2.1; unfold NoWrap; rw [ChunkWalk.toNat_sub hcl.stk.1]; omega) hq
    exact hcl.stk.2.2 i hi
  out := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := byteOfRange (by have := hcl.inv.place.kept; unfold NoWrap; omega) (sumW_kept hq)
    exact hcl.inv.kept i hi
  blk := by simp
  pos := by simp
  apart := .nil

/-- **The claim's entry.** -/
theorem atE (hcl : Clm A D c m S) : ∃ g, AT A D c m S k [] m.dmem cE (fun g _ ↦ Arg c g) g ⟨m, Host.addrOf k⟩ := by
  have hok := hcl.ok (sg0 hcl) hcl.mapped
  have hC : ConOk (CX A D c m S [] m.dmem) L (Gj A D) := conOk hcl
  have hf := g0_fixed (CX A D c m S [] m.dmem) L.F (Gj A D)
  have z : ∀ b : BitVec 64, b + BitVec.ofNat 64 0 = b := fun b ↦ BitVec.add_zero b
  have nn {v : Nat} {b : BitVec 64} (h : WordAt m.dmem b 8 v) : (BitVec.ofNat 64 v).toNat = v := toNat_ofNat_of (ChunkWalk.word_lt h)
  have src := hcl.inv.src
  have e := src.env
  have nu := src.nums
  have gt := fun l hl ↦ (hcl.got l hl).1
  have hE := enter (al := []) (bd := []) (k := k) hok hC (words_ok ?_) ?_ (by simp) (by simp)
  · refine ⟨_, reRet (r := 28) (regs := cE.regs) (weaken (P' := fun g _ ↦ Arg c g) hE fun _ ↦ ⟨(hf.regs .rdx).trans hcl.rdx, (hf.regs .rsi).trans hcl.rsi⟩) (by decide +kernel)
      (by decide) rfl rfl rfl (by decide +kernel) ?_⟩
    have hr := hE.m.regs
    have e5 : g0 (CX A D c m S [] m.dmem) L.F (Gj A D) 5 = A.env := (hf.regs .rdi).trans hcl.rdi
    intro p hp
    have hp : p ∈ ((entryRegs 368).map fun p ↦ if p.1 == .rdi then (p.1, Sym.ptr 1 0) else p) := hp
    unfold entryRegs at hp
    rw [List.map_map] at hp
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hp
    cases r
    case rdi => exact ((hr .rdi (.var 5) (by decide)).trans e5).trans (z _).symm
    all_goals exact hr _ _ (by decide)
  · simp only [L, List.forall_mem_cons]
    refine ⟨⟨trivial, wordAt_of (e 0 _ rfl) rfl ?_⟩, ⟨trivial, wordAt_of (e 1 _ rfl) rfl ?_⟩, ⟨trivial, wordAt_of (e 2 _ rfl) rfl ?_⟩, ⟨trivial, wordAt_of (e 3 _ rfl) rfl ?_⟩,
      ⟨trivial, wordAt_of (e 4 _ rfl) rfl ?_⟩, ⟨trivial, wordAt_of (e 5 _ rfl) rfl ?_⟩, ⟨trivial, wordAt_of (e 6 _ rfl) rfl ?_⟩, ⟨trivial, wordAt_of (e 7 _ rfl) rfl ?_⟩,
      ⟨trivial, wordAt_of (e 8 _ rfl) rfl ?_⟩, ⟨trivial, wordAt_of (e 9 _ rfl) rfl ?_⟩,
      ⟨trivial, wordAt_of (nu (A.rowsP, 2 ^ D.k) (by simp)) (z _) (nn (nu (A.rowsP, 2 ^ D.k) (by simp)))⟩, ⟨trivial, wordAt_of (nu (A.stripP, 16) (by simp)) (z _) rfl⟩,
      ⟨trivial, wordAt_of (nu (A.repP, 2 ^ D.R) (by simp)) (z _) (nn (nu (A.repP, 2 ^ D.R) (by simp)))⟩, ⟨trivial, wordAt_of (nu (A.keptP, A.kept.toNat) (by simp)) (z _) rfl⟩,
      ⟨trivial, wordAt_of (nu (A.winP, 1024) (by simp)) (z _) rfl⟩,
      ⟨trivial, wordAt_of (gt "malloc" (by simp)) (z _) rfl⟩, ⟨trivial, wordAt_of (gt "free" (by simp)) (z _) rfl⟩, ⟨trivial, wordAt_of (gt "memcpy" (by simp)) (z _) rfl⟩,
      fun _ hw ↦ by cases hw⟩ <;>
      first | rfl | (refine congrArg BitVec.toNat (ev_ptr.trans ?_); exact z _)
  · intro r hr
    rw [show L.labs = [(".LCPI689_0", 7), (".LCPI689_1", 8), (".LCPI689_2", 9), (gotLabel "malloc", 10), (gotLabel "free", 11), (gotLabel "memcpy", 12)] from rfl] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

omit [Host] in theorem sE : Shape L [] [] cE := ⟨rfl, rfl, rfl, rfl⟩
omit [Host] in theorem sA : Shape L [] [] cA := ⟨rfl, rfl, rfl, rfl⟩
omit [Host] in theorem sA2 : Shape L [] [] cA2 := ⟨rfl, rfl, rfl, rfl⟩
omit [Host] in theorem sB : Shape L [] [] cB := ⟨rfl, rfl, rfl, rfl⟩
omit [Host] in theorem sC : Shape L [] [] cC := ⟨rfl, rfl, rfl, rfl⟩
omit [Host] in theorem sF2 : Shape L [] [] cF2 := ⟨rfl, rfl, rfl, rfl⟩

/-- The stops. -/
abbrev sites (k : Nat) : List LibSite := [.c "malloc" (Host.addrOf (k + 28)) VecExit, .c "malloc" (Host.addrOf (k + 116)) VecExit]

/-- **The return address is as at the claim's entry** when a segment starts. -/
abbrev Ret (m : MachineData) (d : DataMem) : Prop := word d (rspOf m) = word m.dmem (rspOf m)

/-- The return address's ghost. -/
theorem g16 {B : Cut2} {P : (Nat → BitVec 64) → DataMem → Prop} (hA : AT A D c m S k bs d B P g st) : g 16 = word d (rspOf m) := hA.fixed.ret

/-- It stays when the ghost does. -/
theorem Ret.next {bs' : List (BitVec 64 × Nat)} {d' : DataMem} {B B' : Cut2} {P P' : (Nat → BitVec 64) → DataMem → Prop} {g' : Nat → BitVec 64} {st' : MachineState} (h : Ret m d)
    (hA : AT A D c m S k bs d B P g st) (hA' : AT A D c m S k bs' d' B' P' g' st') (e : g' 16 = g 16) : Ret m d' := (g16 hA').symm.trans (e.trans ((g16 hA).trans h))

/-- **The first buffer**, or a stop. -/
theorem toBuf1 (hp : Placed code k) (hcl : Clm A D c m S) (hS : 368 + rt.budget ≤ S) (hstop : ∀ st, ClaimNull (sites k) st → stop st)
    (cont : ∀ st b g d, b.2 = 24 * El D → Sg A D c m S [b] d → Ret m d → AT A D c m S k [b] d cA2 (fun g _ ↦ Arg c g ∧ g 40 = b.1) g st →
      AllocGo rt S tb (RS A D c ids tb) (sumW A D c) m (fun _ _ ↦ True) stop End n [b] st) :
    AllocGo rt S tb (RS A D c ids tb) (sumW A D c) m (fun _ _ ↦ True) stop End (n + 1) [] ⟨m, Host.addrOf k⟩ := by
  obtain ⟨g, hA⟩ := atE (k := k) hcl
  refine mallocGo hp hcl (sg0 hcl) hS hA sE sA rfl (B := cA) (j := 40) wE (by decide +kernel) (by decide) rfl rfl fun st' bs' g' hsg hA' hr hrf hg ↦ ?_
  have ha : Arg c g' := hA.p.p.of fun i hi ↦ hg i (by omega)
  by_cases h0 : g' 40 = 0
  · refine goRun (Eventually.monoR (nullStop (r := 28) (Cs := sites k) (by simp) hA' rfl (j := 40) (by decide) h0 (hrf h0) ?_) fun _ h ↦ .inl (hstop _ h))
    exact Eventually.bindR (toErr hp hcl hsg hA' sA sF1 rfl rfl wA h0) fun _ ⟨_, h⟩ ↦ errCall hp hcl hsg h sF1 wF1 (hrf h0)
  · obtain rfl : bs' = (g' 40, 24 * El D) :: [] := hr.resolve_left fun h ↦ h0 h.1
    refine goRun (Eventually.bindR (zeroStart (Q := fun g ↦ Arg c g ∧ g 40 = g' 40) hp hcl hsg hA' sA (B := cA8) sCut rfl rfl wA h0 (b := (g' 40, 24 * El D)) (by simp) rfl rfl
      fun g1 e ↦ ⟨ha.of fun i hi ↦ e i (by omega) (by omega), e 40 (by decide) (by decide)⟩) fun st1 ⟨g1, h1⟩ ↦ ?_)
    refine Eventually.monoR (zeroRun (B := cA2) (Q := fun g ↦ Arg c g ∧ g 40 = g' 40) hp hcl hsg (b := (g' 40, 24 * El D)) (by simp) rfl
      (fun g1 g2 e q ↦ ⟨q.1.of fun i hi ↦ e i (by omega) (by omega), (e 40 (by decide) (by decide)).trans q.2⟩) wA8 wA7 wA1 sCut sCut sCut sA2
      rfl rfl rfl rfl rfl rfl rfl rfl h1) fun st2 ⟨g2, h2⟩ ↦ .inr (cont st2 _ g2 _ rfl hsg (Ret.next rfl hA hA' (hg 16 (by decide))) h2)

/-- **Both buffers**, or a stop. -/
theorem toBufs (hp : Placed code k) (hcl : Clm A D c m S) (hS : 368 + rt.budget ≤ S) (hstop : ∀ st, ClaimNull (sites k) st → stop st)
    (cont : ∀ st b1 b2 g d, b1.2 = 24 * El D → b2.2 = 24 * El D → Sg A D c m S [b2, b1] d → Ret m d → AT A D c m S k [b2, b1] d cC (fun g _ ↦ Buf c b1 b2 g) g st →
      AllocGo rt S tb (RS A D c ids tb) (sumW A D c) m (fun _ _ ↦ True) stop End n [b2, b1] st) :
    AllocGo rt S tb (RS A D c ids tb) (sumW A D c) m (fun _ _ ↦ True) stop End (n + 2) [] ⟨m, Host.addrOf k⟩ := by
  refine toBuf1 (n := n + 1) hp hcl hS hstop fun st b1 g d hb1 hsg0 hret hA ↦ ?_
  refine mallocGo hp hcl hsg0 hS hA sA2 sB rfl (B := cB) (j := 41) wA2 (by decide +kernel) (by decide) rfl rfl fun st' bs' g' hsg hA' hr hrf hg ↦ ?_
  have ha : Arg c g' := hA.p.p.1.of fun i hi ↦ hg i (by omega)
  have h40 : g' 40 = b1.1 := (hg 40 (by decide)).trans hA.p.p.2
  by_cases h0 : g' 41 = 0
  · refine goRun (Eventually.monoR (nullStop (r := 116) (Cs := sites k) (by simp) hA' rfl (j := 41) (by decide) h0 (hrf h0) ?_) fun _ h ↦ .inl (hstop _ h))
    refine Eventually.bindR (toErr hp hcl hsg hA' sB sF2 rfl rfl wB h0) fun _ ⟨_, h⟩ ↦ ?_
    have hok := hcl.ok hsg hcl.mapped
    refine Eventually.bindR (P := fun st ↦ ∃ g, AT A D c m S k bs' st'.data.dmem cF3 (fun _ _ ↦ True) g st) ?_ fun _ ⟨_, h⟩ ↦ errCall hp hcl hsg h sF3 wF3 (hrf h0)
    refine walkAt (fun _ _ h ↦ h) hp hok (conOk hcl) sF2 h (by simp) noOwn wF2 (fun lf hk ↦ ?_) fun lf st1 hk hm _ hpc ↦ ?_
    · obtain ⟨i, hs, -⟩ := at_of hk; rw [hs]; trivial
    obtain ⟨i, hs, hk⟩ := at_of hk
    have hpc : st1.pc = Host.addrOf (k + i) := by rw [hs] at hpc; exact hpc
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨rfl, hk⟩ := hk
    exact .done _ ⟨_, step hok (conOk hcl) h sF2 noOwn sF3 hm hpc hk (by simp) (by simp) noOwn (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) fun _ ↦ trivial⟩
  · obtain rfl : bs' = (g' 41, 24 * El D) :: [b1] := hr.resolve_left fun h ↦ h0 h.1
    have hQ : ∀ g1 g2 : Nat → BitVec 64, (∀ i, i ≠ 51 → i ≠ 52 → g2 i = g1 i) → Buf c b1 (g' 41, 24 * El D) g1 → Buf c b1 (g' 41, 24 * El D) g2 := fun g1 g2 e q ↦
      q.of fun i hi ↦ e i (by omega) (by omega)
    refine goRun (Eventually.bindR (zeroStart (Q := Buf c b1 (g' 41, 24 * El D)) hp hcl hsg hA' sB (B := cB8) sCut rfl rfl wB h0 (b := (g' 41, 24 * El D)) (by simp) rfl rfl
      fun g1 e ↦ hQ g' g1 e ⟨ha, h40, rfl⟩) fun st1 ⟨g1, h1⟩ ↦ ?_)
    exact Eventually.monoR (zeroRun (B := cC) (Q := Buf c b1 (g' 41, 24 * El D)) hp hcl hsg (b := (g' 41, 24 * El D)) (by simp) rfl
      hQ wB8 wB7 wB1 sCut sCut sCut sC rfl rfl rfl rfl rfl rfl rfl rfl h1) fun st2 ⟨g2, h2⟩ ↦ .inr (cont st2 b1 _ g2 _ hb1 rfl hsg (hret.next hA hA' (hg 16 (by decide))) h2)

end

end

end ProverX64V3Clmul.Whir.SumStrips
