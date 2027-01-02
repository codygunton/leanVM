module

public import ProverAsm.Bus.X64.Products.Frame
public import ProverAsm.Bus.X64.Products.Two.RunsFacts
import all ProverAsm.Bus.X64.Products.Two.RunsFacts
import ProverAsm.Bus.X64.Products.Two.RunsCuts
import all ProverAsm.Bus.X64.Products.Two.RunsCuts
import ProverAsm.Bus.X64.Products.Two.RunsWalks
import ProverAsm.Bus.X64.Products.Two.Take
import all ProverAsm.Bus.X64.Products.Two.Take
import ProverAsm.Bus.X64.Products.Two.Pad
import all ProverAsm.Bus.X64.Products.Two.Pad
import ProverAsm.Bus.X64.Products.Kit.Path
import ProverAsm.Bus.X64.Products.Kit.PathWant
import ProverAsm.Bus.X64.Products.Kit.PathHeap
import ProverAsm.Bus.X64.Products.Kit.FrameCopy
import ProverAsm.Bus.X64.Products.Kit.Stops
import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Bus.X64.Products.Begin.Copy
import all ProverAsm.Bus.X64.Products.Begin.Copy
import ProverAsm.Bus.X64.Products.Round.WeightsFacts
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# A step of two levels: a tree's runs of ones are carried to the step's level (2341 to 2665)

- `Src`: the runs, and what bounds them. `Vc`: the `Vec` of the kept ones.
- `second`: the loop once a run is kept. `first`: the loop before that, from its head to the `Vec` at `fin`.
-/

namespace ProverAsm.Bus.X64.Products.Two

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Stages ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Frame ProverAsm.Statement.Transcript
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Model.Gkr (coarsen)
open ProverAsm.Bus.X64.Products.Begin (add64 ofNat_word)
open ProverAsm.Bus.X64.Products.Round (shl_apply)
open ProverAsm.Bus.X64.LayoutTables.Pair (wordAt_of_usizeAt)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (jumpTargets)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

/-- The paths stay in wider ranges. -/
theorem stay_in {L L' : List (Nat × Nat)} {ws : List Want} (h : stays L ws = true) (h' : within L L' = true) : stays L' ws = true := List.all_eq_true.mpr fun w hw ↦ by
  have := List.all_eq_true.mp h w hw
  simp only [Bool.or_eq_true, Bool.and_eq_true] at this ⊢
  exact this.imp_right fun h ↦ ⟨h.1, within_trans h.2 h'⟩

/-- The places' registers and words. -/
theorem co_ok : ∀ t < 3, (co t).oEnd + 8 ≤ 3072 ∧ clear [(40, 64), (96, 104)] (co t).oEnd 8 = true ∧ 0 < (co t).ret1 ∧ 0 < (co t).ret2 ∧ calleeSaved (co t).lo1 = true ∧ calleeSaved (co t).next = true ∧ calleeSaved (co t).after = true ∧
    calleeSaved (co t).cap = true := by decide

/-- The name by which the place calls `realloc`. -/
def growSym (t : Nat) : Label := if t = 0 then "realloc@GOTPCREL" else rustReallocLabel

theorem run_calls : ∀ t < 3, (calls.any fun c ↦ c == ((co t).ret1 - 1, some "malloc@GOTPCREL")) = true ∧ (calls.any fun c ↦ c == ((co t).ret2 - 1, some (growSym t))) = true := by decide +kernel

/-- **A tree's runs of ones** at `a`, in a block that the stretch holds, with `n` levels to go up. -/
structure Src (hold : List (BitVec 64 × Nat)) (h0 : MachineData) (n : Nat) (a : BitVec 64) (rs : List (Nat × Nat)) : Prop where
  ranges : RangesAt h0.dmem a rs
  held : ∀ x ∈ (Buf.mk a rs.length).block 16, x ∈ hold
  small : ∀ r ∈ rs, r.1 < 2 ^ 62 ∧ r.2 < 2 ^ 63
  few : rs.length ≤ 2 ^ 56
  shift : n ≤ 62

/-- **The `Vec` of the kept runs `xs`** in the buffer `V`. -/
structure Vc (V : Buf) (xs : List (Nat × Nat)) (d : DataMem) : Prop where
  ranges : RangesAt d V.ptr xs
  le : xs.length ≤ V.cap
  ne : V.ptr ≠ 0
  aligned : V.ptr.toNat % 8 = 0

theorem Vc.keep {V : Buf} {xs : List (Nat × Nat)} {d d' : DataMem} (h : Vc V xs d) (ha : Ag d d' V.ptr (16 * V.cap)) : Vc V xs d' := ⟨Ag.ranges h.ranges (ha.head (by have := h.le; omega)), h.le, h.ne, h.aligned⟩

/-- The frame's words that the loops read: the shift, its mask, the runs' end. -/
structure Wd (C : Co) (m0 : MachineData) (n : Nat) (e : BitVec 64) (m : MachineData) : Prop where
  sh : FW m0 m 160 n
  ma : FW m0 m 224 (maskOf n).toNat
  fin : FW m0 m C.oEnd e.toNat

theorem Wd.keep {C : Co} {m0 m m' : MachineData} {n : Nat} {e : BitVec 64} {L : List (Nat × Nat)} (h : Wd C m0 n e m) (hf : FrSame m0 L m.dmem m'.dmem) (h1 : clear L 160 8 = true) (h2 : clear L 224 8 = true) (h3 : clear L C.oEnd 8 = true) (h4 : C.oEnd + 8 ≤ 3072) :
    Wd C m0 n e m' := ⟨hf.word h1 (by decide) h.sh, hf.word h2 (by decide) h.ma, hf.word h3 h4 h.fin⟩

/-- **The registers of the second loop's end**, with the `Vec` of `c` runs in the buffer `V`. -/
structure En (C : Co) (n c : Nat) (V : Buf) (m : MachineData) : Prop where
  rax : reg m .rax = V.ptr
  len : reg m C.len = BitVec.ofNat 64 c
  cap : reg m .r8 = BitVec.ofNat 64 V.cap
  sh : reg m C.sh = BitVec.ofNat 64 n
  ma : reg m C.ma = maskOf n

/-- **The registers of the second loop.** -/
structure Rg (C : Co) (n c : Nat) (e : BitVec 64) (V : Buf) (m : MachineData) : Prop extends En C n c V m where
  fin : ∀ r ∈ C.rEnd.toList, reg m r = e

/-- One run more in a buffer. -/
theorem ranges_append {d : DataMem} {a : BitVec 64} {xs : List (Nat × Nat)} {r : Nat × Nat} (h : RangesAt d a xs) (hw : NoWrap a (16 * (xs.length + 1))) (h1 : UsizeAt d (off a (16 * xs.length)) r.1) (h2 : UsizeAt d (off a (16 * xs.length + 8)) r.2) :
    RangesAt d a (xs ++ [r]) := by
  refine ⟨by rw [List.length_append]; exact hw, fun i hi ↦ ?_⟩
  by_cases h3 : i < xs.length
  · rw [List.getElem_append_left h3]; exact h.2 i h3
  · obtain rfl : i = xs.length := by rw [List.length_append, List.length_singleton] at hi; omega
    rw [List.getElem_append_right le_rfl]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    exact ⟨h1, h2⟩

/-- The bytes that `realloc` copied. -/
theorem copied {d d' : DataMem} {a b : BitVec 64} {N j : Nat} (h : BytesAt d' b (NativeRustcX64.bytesOf d a N)) (hj : j < N) (hm : (d.get? (a + BitVec.ofNat 64 j)).isSome) : d'.get? (b + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j) := by
  rw [h j (by simpa [NativeRustcX64.bytesOf] using hj)]
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hm
  rw [hv]
  rfl

/-- Runs that `realloc` copied. -/
theorem ranges_copied {d d' : DataMem} {a b : BitVec 64} {xs : List (Nat × Nat)} {N : Nat} (h : RangesAt d a xs) (hc : BytesAt d' b (NativeRustcX64.bytesOf d a N)) (hN : 16 * xs.length ≤ N) (hw : NoWrap b (16 * xs.length)) : RangesAt d' b xs := by
  have key : ∀ o v, o + 8 ≤ N → UsizeAt d (off a o) v → UsizeAt d' (off b o) v := fun o v ho hu ↦ by
    have hw := wordAt_of_usizeAt hu
    refine ProverAsm.Bus.X64.usizeAt_of_wordAt (word_moved hw fun i hi ↦ ?_) hu.1
    have hm := hw.1 i hi
    unfold off at hm ⊢
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hm
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact copied hc (by omega) hm
  exact ⟨hw, fun i hi ↦ ⟨key _ _ (by omega) (h.2 i hi).1, key _ _ (by omega) (h.2 i hi).2⟩⟩

theorem shl4 (n : Nat) : BinOp.shl.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * n) := by
  rw [shl_apply _ (by decide), BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 4 = BitVec.ofNat 64 16 by decide, ← BitVec.ofNat_mul, Nat.mul_comm]

/-- The ghosts of the loops' cuts, 18 to 31. -/
def gh (r1 r2 e : BitVec 64) (n : Nat) (r : Nat × Nat) (left : Nat) (nx v : BitVec 64) (c cap lo hi : Nat) : List (BitVec 64) :=
  [r1, r2, e, BitVec.ofNat 64 n, maskOf n, BitVec.ofNat 64 r.1, BitVec.ofNat 64 r.2, BitVec.ofNat 64 left, nx, v, BitVec.ofNat 64 c, BitVec.ofNat 64 cap, BitVec.ofNat 64 lo, BitVec.ofNat 64 hi]

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 h0 : MachineData} {k : Nat} {s0 st : MachineState}
  {lines : Nat → BitVec 64 × Nat} {R : MachineState → Prop} {own l1 l2 hold : List (BitVec 64 × Nat)} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8} {L : List (Nat × Nat)}

local notation "Path'" => Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 Reg64.rdx) g.ps
local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0

/-- A run as the code reads it, in its place. -/
theorem src_at (H : Home') {n : Nat} {a : BitVec 64} {rs : List (Nat × Nat)} (Q : Src hold h0 n a rs) {f : Nat} {m : MachineData} (P : Path' L hold h0 lines f l1 l2 σ' pv sp bytes m) {i : Nat} (hi : i < rs.length) :
    Seen S m0 m.dmem (a + BitVec.ofNat 64 (16 * i), 16) ∧ (a, 16 * rs.length) ∈ l1 ++ pv.block 1 ++ l2 ∧ a + BitVec.ofNat 64 (16 * i) ≠ a + BitVec.ofNat 64 (16 * rs.length) ∧ ByteWord m.dmem (a + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 rs[i].1) ∧
      ByteWord m.dmem (a + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 8) 8 (BitVec.ofNat 64 rs[i].2) := by
  have hb : (a, 16 * rs.length) ∈ hold := Q.held _ (by rw [Buf.block, ite_eq_right (by show rs.length ≠ 0; omega)]; exact List.mem_singleton_self _)
  have hm := P.mem hb
  have lb := own_live P.kept hm
  have r := Ag.ranges Q.ranges (Buf.ag (b := ⟨a, rs.length⟩) (z := 16) P.own Q.held le_rfl)
  obtain ⟨r1, r2⟩ := r.2 i hi
  refine ⟨(own_seen H P.kept hm).part (by simp only; omega) (by decide), hm, fun e ↦ ?_, ?_, ?_⟩
  · have h5 := lb.2.2.2.2.2
    simp only at h5
    have := congrArg BitVec.toNat e
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
    omega
  · rw [BitVec.add_zero]; exact .ofNat (wordAt_of_usizeAt r1)
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact .ofNat (wordAt_of_usizeAt r2)

/-- The registers of the second loop as a cut has them. -/
theorem vec_regs {C : Co} {n c : Nat} {e : BitVec 64} {V : Buf} {m : MachineData} (G : Rg C n c e V m) {env : Env} (h0' : reg m .rsp = (Sym.ptr 0 8).eval env) (h20 : env.vars 20 = e) (h21 : env.vars 21 = BitVec.ofNat 64 n) (h22 : env.vars 22 = maskOf n)
    (h27 : env.vars 27 = V.ptr) (h28 : env.vars 28 = BitVec.ofNat 64 c) (h29 : env.vars 29 = BitVec.ofNat 64 V.cap) : ∀ p ∈ vecR C, reg m p.1 = p.2.eval env := fun p hp ↦ by
  rcases List.mem_append.mp hp with hp | hp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [h0', G.rax.trans h27.symm, G.len.trans h28.symm, G.cap.trans h29.symm, G.sh.trans h21.symm, G.ma.trans h22.symm]
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    exact (G.fin r hr).trans h20.symm

/-- The words of the loops as a cut has them. -/
theorem kept_words {C : Co} {n : Nat} {e : BitVec 64} {m : MachineData} (W : Wd C m0 n e m) {A : Cut2} {gs : Nat → BitVec 64} {rs : List (BitVec 64 × Nat)} (H : Home') (hrs : A.regions gs = frameReg m0 :: rs) (h20 : gs 20 = e) (h21 : gs 21 = BitVec.ofNat 64 n)
    (h22 : gs 22 = maskOf n) : ∀ w ∈ keptW C, ByteWord m.dmem ((A.envAt k gs m).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (A.envAt k gs m)) := fun w hw ↦ by
  simp only [keptW, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · refine frame_in (k := k) (st := ⟨m, 0⟩) H hrs (show ByteWord m.dmem (gf m0 160) 8 (gs 21) from ?_)
    rw [h21]; exact .ofNat W.sh
  · refine frame_in (k := k) (st := ⟨m, 0⟩) H hrs (show ByteWord m.dmem (gf m0 224) 8 (gs 22) from ?_)
    rw [h22]; exact .of W.ma rfl
  · refine frame_in (k := k) (st := ⟨m, 0⟩) H hrs (show ByteWord m.dmem (gf m0 C.oEnd) 8 (gs 20) from ?_)
    rw [h20]; exact .of W.fin rfl

/-- **A refused allocation**, with the words `fs` of the frame. -/
theorem refused_at (H : Home') (hp : Placed productsCode k) {A : Cut2} {fs : List (Nat × Sym)} (hA : A.regs = [(.rsp, .ptr 0 8), (.rax, .lit 0)] ∧ A.words = fs.map (fun x ↦ fw x.1 x.2) ∧ A.labels = [] ∧ A.aliases = [] ∧ A.vregs = [] ∧ A.bounds = []) {ws : List Want} {cuts : List Nat}
    (hw : walkOk productsCode jumpTargets cuts A ws = true) (hst : stays [(0, 3072)] ws = true) (hrs : A.regions (ghosts m0 []) = frameReg m0 :: []) (hfs : AllOf (fun x : Nat × Sym ↦ FW m0 st.data x.1 (x.2.eval (A.envAt k (ghosts m0 []) st.data)).toNat) fs) {w : Want} (e : ws = [w]) {ret : Nat} (hws : w.stop = some (.call errL ret)) (hwd : w.dead = false) (hwr : w.wrR = [])
    (hrg : (Reg64.rdi, Sym.lit 8) ∈ w.regs) (P : Path' L hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data) (hpc : st.pc = Host.addrOf (k + A.i)) (hx : reg st.data .rax = 0) (href : Host.refuses) {f : Label} {c : MachineState} (hc : ∀ C : BitVec 64 → Prop, C (reg st.data .rax) → ∀ st'', Reaches st st'' → AnsweredVia s0 f (retOf c.data) C (fun _ _ ↦ True) st'')
    {r : Nat} (hr : 0 < r) (hret : retOf c.data = Host.addrOf (k + r)) {nm : Label} (hcl : (calls.any fun c ↦ c == (r - 1, some nm)) = true) (hlk : allocOf.lookup nm = some (f, (· = 0))) (stop : ∀ st', ProductsRefused k s0 st' → R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hA
  subst e
  have P0 : Path' [(0, 3072)] [] st.data lines (depth m0) l1 l2 σ' pv sp bytes st.data := Path.start P.kept P.tr fun _ h ↦ by cases h
  refine P0.want H (psIn g m0) hp (c := (0, 0)) hw hst hrs (fun _ h ↦ by cases h) .nil hpc (fun p hp' ↦ ?_) (fun w hw' ↦ by rw [a2] at hw'; obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hw'; exact frame_in H hrs (.of (mem_of_allOf hfs hx') rfl)) (fun _ h ↦ by rw [a3] at h; cases h) (fun _ h ↦ by rw [a4] at h; cases h) (fun _ h ↦ by rw [a5] at h; cases h)
    (fun _ h ↦ by rw [a6] at h; cases h) (.inl (by simp [hwr])) (fun w' hw' p hp' ↦ by rw [List.mem_singleton.mp hw', hwr] at hp'; cases hp') (Reaches.refl _) ⟨fun st1 G hs1 _ ↦ .done _ (stop _ ?_), trivial⟩
  · rw [a1] at hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    exacts [(P.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm, hx]
  · have h1 := (G.stop _ hws).1
    obtain ⟨-, -, -, r1, -⟩ := G.live hwd
    have h2 := mem_of_allOf r1 hrg
    refine lib_stop (i := r - 1) hcl hlk ?_ (.inl ⟨h1, by rw [h2]; show BitVec.ofNat 64 8 ≠ 0; decide, href⟩)
    rw [Nat.sub_add_cancel hr, ← hret]
    exact hc _ hx _ hs1

/-- **A refused allocation** of four runs or more. -/
theorem refused (H : Home') (hp : Placed productsCode k) {A : Cut2} (hA : A.regs = [(.rsp, .ptr 0 8), (.rax, .lit 0)] ∧ A.words = [] ∧ A.labels = [] ∧ A.aliases = [] ∧ A.vregs = [] ∧ A.bounds = []) {ws : List Want} {cuts : List Nat}
    (hw : walkOk productsCode jumpTargets cuts A ws = true) (hst : stays [(0, 3072)] ws = true) (hrs : A.regions (ghosts m0 []) = frameReg m0 :: []) {w : Want} (e : ws = [w]) {ret : Nat} (hws : w.stop = some (.call errL ret)) (hwd : w.dead = false) (hwr : w.wrR = [])
    (hrg : (Reg64.rdi, Sym.lit 8) ∈ w.regs) (P : Path' L hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data) (hpc : st.pc = Host.addrOf (k + A.i)) (hx : reg st.data .rax = 0) (href : Host.refuses) {f : Label} {c : MachineState} (hc : ∀ C : BitVec 64 → Prop, C (reg st.data .rax) → ∀ st'', Reaches st st'' → AnsweredVia s0 f (retOf c.data) C (fun _ _ ↦ True) st'')
    {r : Nat} (hr : 0 < r) (hret : retOf c.data = Host.addrOf (k + r)) {nm : Label} (hcl : (calls.any fun c ↦ c == (r - 1, some nm)) = true) (hlk : allocOf.lookup nm = some (f, (· = 0))) (stop : ∀ st', ProductsRefused k s0 st' → R st') : Eventually (step1 Host.exe) R st :=
  refused_at (fs := []) H hp hA hw hst hrs trivial e hws hwd hwr hrg P hpc hx href hc hr hret hcl hlk stop

set_option maxHeartbeats 2000000 in
/-- **The second loop**: from its head with `i` runs read to the end, with the `Vec` of the kept ones. -/
theorem second (H : Home') (hp : Placed productsCode k) (hre : ReallocSpec rt Sr) (hre' : RustReallocSpec rt Sr) (hSr : Sr + 3184 ≤ S) (hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live) {t : Nat} (ht : t < 3) {n : Nat} {a : BitVec 64} {rs : List (Nat × Nat)}
    (Q : Src hold h0 n a rs) (h13 : reg h0 .r13 = BitVec.ofNat 64 (2 ^ 59)) (hL : within [(40, 64), (96, 104)] L = true) (stop : ∀ st', ProductsRefused k s0 st' → R st')
    (cont : ∀ st' σ'' V, st'.pc = Host.addrOf (k + (co t).fin) → Path' L hold h0 lines (depth m0) l1 (V.block 16 ++ l2) σ'' pv sp bytes st'.data → Wd (co t) m0 n (a + BitVec.ofNat 64 (16 * rs.length)) st'.data →
      En (co t) n (coarsen rs n).length V st'.data → Vc V (coarsen rs n) st'.data.dmem → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    ∀ j i, i + j = rs.length → ∀ st σ' V, st.pc = Host.addrOf (k + (co t).loop) → Path' L hold h0 lines (depth m0) l1 (V.block 16 ++ l2) σ' pv sp bytes st.data → 0 < V.cap → (V.ptr, 16 * V.cap) ∉ hold → Wd (co t) m0 n (a + BitVec.ofNat 64 (16 * rs.length)) st.data →
      Rg (co t) n (coarsen (rs.take i) n).length (a + BitVec.ofNat 64 (16 * rs.length)) V st.data → reg st.data (co t).next = a + BitVec.ofNat 64 (16 * i) → Vc V (coarsen (rs.take i) n) st.data.dmem → Reaches s0 st → Eventually (step1 Host.exe) R st := by
  obtain ⟨c1, c2, -, c4, -, c6, c7, c8⟩ := co_ok t ht
  have hstay := runs_stay t ht
  simp only [Bool.and_eq_true] at hstay
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, sLoop⟩, sEnd⟩, sPush⟩, sFull⟩, sGrew⟩, -⟩, -, sStuck⟩ := hstay
  let e := a + BitVec.ofNat 64 (16 * rs.length)
  have vb : ∀ {V : Buf}, 0 < V.cap → V.block 16 = [(V.ptr, 16 * V.cap)] := fun h ↦ by rw [Buf.block, ite_eq_right (by omega)]
  have vmem : ∀ {V : Buf}, 0 < V.cap → (V.ptr, 16 * V.cap) ∈ l1 ++ pv.block 1 ++ (V.block 16 ++ l2) := fun h ↦ List.mem_append_right _ (List.mem_append_left _ (vb h ▸ List.mem_singleton_self _))
  intro j
  induction j with
  | zero =>
    intro i hij st σ' V hpc P hV hn W G hnx X hs
    obtain rfl : i = rs.length := by omega
    rw [List.take_length] at G X
    let vs := gh 0 0 e n (0, 0) 0 0 V.ptr (coarsen rs n).length V.cap 0 0
    have hrs : (atEnd (co t)).regions (ghosts m0 vs) = frameReg m0 :: [] := rfl
    refine P.want H (psIn g m0) hp (c := (0, 0)) (loop_ok t ht).2 (stay_in sEnd rfl) hrs (fun _ h ↦ by cases h) .nil hpc (fun p hp' ↦ ?_) (kept_words W H hrs rfl rfl rfl) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
      (fun _ h ↦ by cases h) (.inl rfl) (fun w hw p hp' ↦ ?_) hs ⟨fun st1 G1 hs1 hlv ↦ ?_, fun st1 G1 hs1 _ ↦ ?_, trivial⟩
    · rcases List.mem_cons.mp hp' with rfl | hp'
      · exact hnx
      · exact vec_regs G ((P.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm) rfl rfl rfl rfl rfl rfl p hp'
    · simp only [wEnd, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> cases hp'
    · obtain ⟨P1, q1⟩ := hlv rfl
      obtain ⟨-, f1, -, r1, -, -⟩ := G1.live rfl
      exact cont st1 σ' V (G1.stop _ rfl) P1 (W.keep f1 rfl rfl rfl c1) ⟨r1.2.2.1, r1.2.2.2.1, r1.2.2.2.2.1, r1.1, r1.2.1⟩ (X.keep fun i hi ↦ q1 _ (P.kept.own_stk H (vmem hV) (inRange_lt' hi)) fun h ↦ absurd rfl h) hs1
    · have := G1.conds.1
      exact absurd (this.symm.trans ((eq_dec _ _).trans (decide_eq_true rfl))) (by decide)
  | succ j ih =>
    intro i hij st σ' V hpc P hV hn W G hnx X hs
    have hi : i < rs.length := by omega
    obtain ⟨s1, -, hne, b1, b2⟩ := src_at H Q P hi
    have hsm := Q.small _ (List.getElem_mem hi)
    have hbd := up_lt hsm.1 hsm.2 Q.shift
    have hnext : coarsen (rs.take (i + 1)) n = coarsen (rs.take i) n ++ if (up n rs[i]).1 < (up n rs[i]).2 then [up n rs[i]] else [] := by rw [List.take_succ_eq_append_getElem hi, coarsen_append]
    have hk0 : (coarsen (rs.take i) n).length ≤ i := (coarsen_length _ _).trans (List.length_take_le _ _)
    have hq : a + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 16 = a + BitVec.ofNat 64 (16 * (i + 1)) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact congrArg (fun n ↦ a + BitVec.ofNat 64 n) (by omega)
    generalize hxs : coarsen (rs.take i) n = xs at *
    let c := xs.length
    -- once the run is stored
    have keep : ∀ {st1 st2 : MachineState} {σ2 : RtState} {V : Buf}, 0 < V.cap → (V.ptr, 16 * V.cap) ∉ hold → c < V.cap → (up n rs[i]).1 < (up n rs[i]).2 → Path' L hold h0 lines (depth m0) l1 (V.block 16 ++ l2) σ2 pv sp bytes st1.data → Vc V xs st1.data.dmem →
        st2.pc = Host.addrOf (k + (co t).loop) → Path' L hold h0 lines (depth m0) l1 (V.block 16 ++ l2) σ2 pv sp bytes st2.data → Wd (co t) m0 n e st2.data → Rg (co t) n (c + 1) e V st2.data → reg st2.data (co t).next = a + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 16 →
        (∀ q, ¬ scratchRet m0 S q → ¬ InRange (V.ptr + BitVec.ofNat 64 (16 * c)) 16 q → st2.data.dmem.get? q = st1.data.dmem.get? q) → WordAt st2.data.dmem (V.ptr + BitVec.ofNat 64 (16 * c) + BitVec.ofNat 64 0) 8 (up n rs[i]).1 →
        WordAt st2.data.dmem (V.ptr + BitVec.ofNat 64 (16 * c) + BitVec.ofNat 64 8) 8 (up n rs[i]).2 → Reaches s0 st2 → Eventually (step1 Host.exe) R st2 := by
      intro st1 st2 σ2 V hV hn hroom hlt P1 X1 hpc2 P2 W2 G2 hnx2 same w0 w1 hs2
      have lb := own_live P1.kept (vmem hV)
      have sl : Seen S m0 st1.data.dmem (V.ptr + BitVec.ofNat 64 (16 * c), 16) := (own_seen H P1.kept (vmem hV)).part (o := 16 * c) (k := 16) (by simp only; omega) (by decide)
      have h5 := lb.2.2.2.2.2
      simp only at h5
      have es : coarsen (rs.take (i + 1)) n = xs ++ [up n rs[i]] := by rw [hnext, ite_eq_left hlt]
      refine ih (i + 1) (by omega) st2 σ2 V hpc2 P2 hV hn W2 ?_ (hnx2.trans hq) ?_ hs2
      · rw [es, List.length_append, List.length_singleton]; exact G2
      · rw [es]
        refine ⟨ranges_append (Ag.ranges X1.ranges fun u hu ↦ same _ (P1.kept.own_stk H (vmem hV) (inRange_lt' (by simp only; omega))) fun hx ↦ ?_) (by unfold NoWrap; omega) (ProverAsm.Bus.X64.usizeAt_of_wordAt ?_ hbd.1) (ProverAsm.Bus.X64.usizeAt_of_wordAt ?_ hbd.2),
          by rw [List.length_append, List.length_singleton]; exact hroom, X1.ne, X1.aligned⟩
        · have h6 := (inRange_iff sl.noWrap).mp hx
          rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at h6
          omega
        · rw [BitVec.add_zero] at w0; exact w0
        · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at w1; exact w1
    let q := a + BitVec.ofNat 64 (16 * i)
    let vs := gh q 0 e n rs[i] 0 0 V.ptr c V.cap 0 0
    have hrs : (atLoop (co t)).regions (ghosts m0 vs) = frameReg m0 :: [(q, 16)] := rfl
    have bq : ((atLoop (co t)).envAt k (ghosts m0 vs) st.data).base 1 = q := base_at (i := 0) hrs rfl
    refine P.want H (psIn g m0) hp (c := (0, 0)) (loop_ok t ht).1 (stay_in sLoop rfl) hrs (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact s1) (List.pairwise_singleton _ _) hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun _ h ↦ by cases h)
      (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (.inl rfl) (fun w hw p hp' ↦ ?_) hs ⟨fun st1 G1 hs1 _ ↦ ?_, fun st1 G1 hs1 hlv ↦ ?_, fun st1 G1 hs1 hlv ↦ ?_, trivial⟩
    · rcases List.mem_cons.mp hp' with rfl | hp'
      · exact hnx.trans (bq.symm.trans (BitVec.add_zero _).symm)
      · exact vec_regs G ((P.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm) rfl rfl rfl rfl rfl rfl p hp'
    · rcases List.mem_cons.mp hw' with rfl | hw'
      · rw [bq]; exact b1
      rcases List.mem_cons.mp hw' with rfl | hw'
      · rw [bq]; exact b2
      · exact kept_words W H hrs rfl rfl rfl w hw'
    · simp only [wLoop, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> cases hp'
    · have h1 := (eq_dec _ _).symm.trans G1.conds.1
      refine absurd (of_decide_eq_true h1) ?_
      show ¬ Env.base _ 1 + BitVec.ofInt 64 0 = e
      rw [bq, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact hne
    · -- the run is empty at the step's level
      have hsk := (skip_eval (env := (atLoop (co t)).envAt k (ghosts m0 vs) st.data) hsm.1 hsm.2 Q.shift rfl rfl rfl rfl).symm.trans G1.conds.1
      have hlt : ¬ (up n rs[i]).1 < (up n rs[i]).2 := fun h ↦ by rw [decide_eq_true h] at hsk; exact absurd hsk (by decide)
      obtain ⟨P1, q1⟩ := hlv rfl
      obtain ⟨-, f1, -, r1, -, -⟩ := G1.live rfl
      have es : coarsen (rs.take (i + 1)) n = xs := by rw [hnext, ite_eq_right hlt, List.append_nil]
      refine ih (i + 1) (by omega) st1 σ' V (G1.stop _ rfl) P1 hV hn (W.keep f1 rfl rfl rfl c1) ?_ (r1.1.trans ?_) ?_ hs1
      · rw [es]
        exact ⟨⟨r1.2.1, r1.2.2.1, r1.2.2.2.1, r1.2.2.2.2.1, r1.2.2.2.2.2.1⟩, fun r hr ↦ mem_of_allOf r1 (a := (r, .var 20)) (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩)))⟩
      · show Env.base _ 1 + BitVec.ofInt 64 16 = _
        rw [bq]; exact hq
      · rw [es]
        exact X.keep fun u hu ↦ q1 _ (P.kept.own_stk H (vmem hV) (inRange_lt' hu)) fun h ↦ absurd rfl h
    · -- the run is kept
      have hsk := (skip_eval (env := (atLoop (co t)).envAt k (ghosts m0 vs) st.data) hsm.1 hsm.2 Q.shift rfl rfl rfl rfl).symm.trans G1.conds.1
      have hlt : (up n rs[i]).1 < (up n rs[i]).2 := by
        by_contra h
        rw [decide_eq_false h] at hsk; exact absurd hsk (by decide)
      obtain ⟨P1, q1⟩ := hlv rfl
      obtain ⟨-, f1, -, r1, -, -⟩ := G1.live rfl
      have g1 : reg st1.data (co t).after = q + BitVec.ofNat 64 16 := r1.1.trans (by show Env.base _ 1 + BitVec.ofInt 64 16 = _; rw [bq]; rfl)
      have g2 : reg st1.data .rbx = BitVec.ofNat 64 (up n rs[i]).1 := r1.2.1.trans (lo_eval (by omega) Q.shift rfl rfl rfl)
      have g3 : reg st1.data .r12 = BitVec.ofNat 64 (up n rs[i]).2 := r1.2.2.1.trans (hi_eval hsm.2 Q.shift rfl rfl)
      have G' : Rg (co t) n c e V st1.data := ⟨⟨r1.2.2.2.1, r1.2.2.2.2.1, r1.2.2.2.2.2.1, r1.2.2.2.2.2.2.1, r1.2.2.2.2.2.2.2.1⟩, fun r hr ↦ mem_of_allOf r1 (a := (r, .var 20)) (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩)))⟩
      have W1 := W.keep f1 rfl rfl rfl c1
      have X1 := X.keep fun u hu ↦ q1 _ (P.kept.own_stk H (vmem hV) (inRange_lt' hu)) fun h ↦ absurd rfl h
      have hpc1 := G1.stop _ rfl
      -- the place for the run in a `Vec` with room
      have slot : ∀ {m : MachineData} {σ2 : RtState} {V : Buf}, 0 < V.cap → c < V.cap → Path' L hold h0 lines (depth m0) l1 (V.block 16 ++ l2) σ2 pv sp bytes m →
          Seen S m0 m.dmem (V.ptr + BitVec.ofNat 64 (16 * c), 16) ∧ ∀ q, InRange (V.ptr + BitVec.ofNat 64 (16 * c)) 16 q → InRange V.ptr (16 * V.cap) q := fun {m σ2 V} hV hc P ↦ by
        have s2 : Seen S m0 m.dmem (V.ptr + BitVec.ofNat 64 (16 * c), 16) := (own_seen H P.kept (vmem hV)).part (o := 16 * c) (k := 16) (by simp only; omega) (by decide)
        have h5 := (own_live P.kept (vmem hV)).2.2.2.2.2
        simp only at h5
        refine ⟨s2, fun q hq ↦ ?_⟩
        have h6 := (inRange_iff s2.noWrap).mp hq
        rw [toNat_add_ofNat _ _ (by omega)] at h6
        exact (inRange_iff (own_live P.kept (vmem hV)).2.1).mpr (by simp only; omega)
      by_cases hfull : c = V.cap
      · -- the `Vec` is full
        have hc57 : c ≤ 2 ^ 57 := by have := Q.few; omega
        let vs2 := gh (gotAddr "realloc") 0 0 0 (0, 0) 0 (q + BitVec.ofNat 64 16) V.ptr c 0 (up n rs[i]).1 (up n rs[i]).2
        have hrs2 : (atFull (co t)).regions (ghosts m0 vs2) = frameReg m0 :: [(gotAddr "realloc", 8)] := rfl
        have hsy : "realloc" ∈ runtimeSyms := by decide +kernel
        obtain ⟨ce, oe⟩ := cap_eval (env := (atFull (co t)).envAt k (ghosts m0 vs2) st1.data) (c := c) (by omega) hc57 rfl (P1.r13.trans h13)
        refine P1.want H (psIn g m0) hp (c := (0, 0)) (push_ok t ht).2 (stay_in sFull hL) hrs2 (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact got_seen H P1.kept hsy) (List.pairwise_singleton _ _) hpc1 (fun p hp' ↦ ?_) (fun w hw' ↦ ?_)
          (fun p hp' ↦ by rw [List.mem_singleton.mp hp']; exact base_at (i := 0) hrs2 rfl) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (.inl rfl) (fun w hw p hp' ↦ ?_) hs1
          ⟨fun st2 G2 _ _ ↦ ?_, fun st2 G2 _ _ ↦ ?_, fun st2 G2 _ _ ↦ ?_, fun st2 G2 hs2 hlv2 ↦ ?_, trivial⟩
        · simp only [atFull, List.mem_cons, List.not_mem_nil, or_false] at hp'
          rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          exacts [g1, g2, g3, (P1.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs2 0).symm, G'.rax, G'.len, G'.cap.trans (congrArg _ hfull.symm)]
        · rw [List.mem_singleton.mp hw', base_at (i := 0) hrs2 rfl, BitVec.add_zero]; exact got_label P1.kept hsy
        · simp only [wFull, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl | rfl <;> cases hp'
        · have h1 : (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 c)) = true := G2.conds.1
          rw [eq_dec, decide_eq_true rfl] at h1
          exact absurd h1 (by decide)
        · exact absurd (oe.symm.trans G2.conds.1) (by decide)
        · have h1 := (zero_eval (env := (atFull (co t)).envAt k (ghosts m0 vs2) st1.data) (x := .var 28)).symm.trans G2.conds.1
          have h2 := congrArg BitVec.toNat (show BitVec.ofNat 64 c = 0 from of_decide_eq_true h1)
          rw [ofNat_word (by omega)] at h2
          exact absurd h2 (by simp; omega)
        · obtain ⟨P2, q2⟩ := hlv2 rfl
          obtain ⟨-, f2, -, r2, w2, -⟩ := G2.live rfl
          let nc := if 2 * c < 5 then 4 else 2 * c
          have hnc : c < nc ∧ nc ≤ 2 ^ 58 := by
            have h0 : 0 < c := by omega
            simp only [nc]; split <;> omega
          have e16 : ((Sym.bin .shl .W64 capS (.lit 4)).eval ((atFull (co t)).envAt k (ghosts m0 vs2) st1.data)).toNat = 16 * nc := by
            show (BinOp.shl.apply .W64 (capS.eval _) (BitVec.ofNat 64 4)).toNat = _
            rw [ce, shl4, ofNat_word (by omega)]
          have c16 : ((Sym.bin .shl .W64 (.var 28) (.lit 4)).eval ((atFull (co t)).envAt k (ghosts m0 vs2) st1.data)).toNat = 16 * c := by
            show (BinOp.shl.apply .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 4)).toNat = _
            rw [shl4, ofNat_word (by omega)]
          have hst := G2.stop _ rfl
          have X2 := X1.keep fun u hu ↦ q2 _ (P1.kept.own_stk H (vmem hV) (inRange_lt' hu)) fun h ↦ absurd rfl h
          have W2 := W1.keep f2 rfl rfl c2 c1
          have hret := ((run_calls t ht).2)
          have hlk : allocOf.lookup (growSym t) = some ((co t).sym, (· = 0)) := by interval_cases t <;> rfl
          have hold2 : ∀ b ∈ hold, b ∈ l1 ++ l2 := fun b hb ↦ (List.mem_append.mp (P.sub b hb)).elim (List.mem_append_left _) fun h ↦ (List.mem_append.mp h).elim (fun h ↦ absurd (List.mem_singleton.mp (vb hV ▸ h) ▸ hb) hn) (List.mem_append_right _)
          refine Path.regrow H (psIn g m0) hre hre' hSr hop (c := (V.ptr, 16 * V.cap)) hn (by rw [vb hV] at P2; exact P2) (n := 16 * nc) hst.1 r2.1 ?_ (by omega) hs2 (fun st3 σ3 hx why P3 ha ↦ ?_) fun st3 σ3 hx hal hby P3 ha ↦ ?_
          · by_cases h0 : t = 0
            · subst h0
              exact .inl ⟨rfl, (congrArg BitVec.toNat (mem_of_allOf r2 (a := (.rsi, .bin .shl .W64 capS (.lit 4))) (List.mem_append_right _ (List.mem_singleton_self _)))).trans e16⟩
            · have m3 : ∀ x ∈ [(Reg64.rsi, Sym.bin .shl .W64 (.var 28) (.lit 4)), (.rdx, .lit 8), (.rcx, .bin .shl .W64 capS (.lit 4))], reg st2.data x.1 = x.2.eval ((atFull (co t)).envAt k (ghosts m0 vs2) st1.data) := fun x hx ↦
                mem_of_allOf r2 (List.mem_append_right _ (by interval_cases t; exact absurd rfl h0; exact hx; exact hx))
              refine .inr ⟨by interval_cases t; exact absurd rfl h0; rfl; rfl, (congrArg BitVec.toNat (m3 _ (.head _))).trans (c16.trans (by rw [hfull])), (congrArg BitVec.toNat (m3 _ (.tail _ (.head _)))).trans rfl, (congrArg BitVec.toNat (m3 _ (.tail _ (.tail _ (.head _))))).trans e16⟩
          · exact refused (c := st2) H hp ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (grew_ok t ht).2 sStuck rfl rfl rfl rfl rfl (.head _) P3 (ha.pc.trans hst.2) hx why ha.answered c4 hst.2 hret hlk stop
          · -- the new `Vec`
            let V' : Buf := ⟨reg st3.data .rax, nc⟩
            have hV' : 0 < V'.cap := by show 0 < nc; omega
            have P3' : Path' L hold h0 lines (depth m0) l1 (V'.block 16 ++ l2) σ3 pv sp bytes st3.data := by rw [vb hV']; exact P3
            have nd := own_nodup P3.kept
            have hn' : (V'.ptr, 16 * V'.cap) ∉ hold := fun h ↦ by
              have h2 := (List.nodup_cons.mp (List.perm_middle.nodup_iff.mp nd)).1
              exact h2 ((List.mem_append.mp (hold2 _ h)).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _))
            have hw3 := (own_live P3'.kept (vmem hV')).2.2.2.2.2
            simp only at hw3
            have X3 : Vc V' xs st3.data.dmem := ⟨ranges_copied X2.ranges hby (by show 16 * c ≤ min (16 * V.cap) (16 * nc); omega) (by unfold NoWrap; have : V'.cap = nc := rfl; show _ + 16 * c ≤ _; omega), by show c ≤ nc; omega, hx, hal⟩
            have W3 := W2.keep ha.frame rfl rfl rfl c1
            obtain ⟨s3, in3⟩ := slot hV' hnc.1 P3'
            let sl := V'.ptr + BitVec.ofNat 64 (16 * c)
            let vs3 := gh sl 0 e n (0, 0) 0 (q + BitVec.ofNat 64 16) V'.ptr c nc (up n rs[i]).1 (up n rs[i]).2
            have hrs3 : (atGrew (co t)).regions (ghosts m0 vs3) = frameReg m0 :: [(sl, 16)] := rfl
            have bs : ((atGrew (co t)).envAt k (ghosts m0 vs3) st3.data).base 1 = sl := base_at (i := 0) hrs3 rfl
            refine P3'.want H (psIn g m0) hp (c := (V'.ptr, 16 * V'.cap)) (grew_ok t ht).1 (stay_in sGrew rfl) hrs3 (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact s3) (List.pairwise_singleton _ _) (ha.pc.trans hst.2) (fun p hp' ↦ ?_) (fun w hw' ↦ ?_)
              (fun _ h ↦ by cases h) (fun p hp' ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (.inr ⟨List.mem_append_right _ (List.mem_append_left _ (vb hV' ▸ List.mem_singleton_self _)), hn'⟩) (fun w hw p hp' b' n' hb' ↦ ?_) ha.reach
              ⟨fun st4 G4 _ _ ↦ ?_, fun st4 G4 hs4 hlv4 ↦ ?_, trivial⟩
            · simp only [atGrew, growR, List.mem_cons, List.not_mem_nil, or_false] at hp'
              rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl
              exacts [rfl, (P3.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs3 0).symm, (ha.regs _ c7).trans r2.2.1, (ha.regs .rbx rfl).trans r2.2.2.1, (ha.regs .r12 rfl).trans r2.2.2.2.1, ((ha.regs _ c8).trans r2.2.2.2.2.1).trans ce]
            · rcases List.mem_cons.mp hw' with rfl | hw'
              · exact frame_in H hrs3 (.ofNat (ha.frame.word rfl (by decide) (word_nat (by omega) w2.1)))
              · exact kept_words W3 H hrs3 rfl rfl rfl w hw'
            · rw [List.mem_singleton.mp hp']
              show BinOp.add.apply .W64 V'.ptr (BinOp.shl.apply .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 4)) = Env.base _ 1 + BitVec.ofInt 64 0
              rw [bs, shl4, add64, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
            · have : p = (1, 0, 16) := by
                simp only [wGrew, List.mem_cons, List.not_mem_nil, or_false] at hw
                rcases hw with rfl | rfl
                exacts [(by cases hp'), List.mem_singleton.mp hp']
              subst this
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (sl, 16) = some (b', n') from hb'))
              exact in3
            · have h1 := (zero_eval (env := (atGrew (co t)).envAt k (ghosts m0 vs3) st3.data) (x := .var 27)).symm.trans G4.conds.1
              exact absurd (of_decide_eq_true h1) hx
            · obtain ⟨P4, -⟩ := hlv4 rfl
              obtain ⟨-, f4, q4, r4, -, w4⟩ := G4.live rfl
              refine keep hV' hn' hnc.1 hlt P3' X3 (G4.stop _ rfl) P4 (W3.keep f4 rfl rfl rfl c1) ⟨⟨r4.2.1, r4.2.2.1.trans ?_, r4.2.2.2.1, r4.2.2.2.2.1, r4.2.2.2.2.2.1⟩, fun r hr ↦ mem_of_allOf r4 (a := (r, .var 20)) (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩)))⟩ r4.1
                (fun u hu hx' ↦ q4 u hu fun p hp' b n' hb hx2 ↦ ?_) (word_nat hbd.1 (w4.1 sl 16 rfl)) (word_nat hbd.2 (w4.2.1 sl 16 rfl)) hs4
              · show BinOp.add.apply .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 1) = _
                rw [add64, ← BitVec.ofNat_add]
              · rw [List.mem_singleton.mp hp'] at hb hx2
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (sl, 16) = some (b, n') from hb))
                exact hx' ((inRange_iff s3.noWrap).mpr (by simp only at hx2 ⊢; omega))
      · -- the `Vec` has room
        have hroom : c < V.cap := Nat.lt_of_le_of_ne X.le hfull
        have hcap : V.cap < 2 ^ 63 := by have := (own_live P1.kept (vmem hV)).2.2.2.1; simp only at this; omega
        obtain ⟨s3, in3⟩ := slot hV hroom P1
        let sl := V.ptr + BitVec.ofNat 64 (16 * c)
        let vs3 := gh sl 0 e n (0, 0) 0 (q + BitVec.ofNat 64 16) V.ptr c V.cap (up n rs[i]).1 (up n rs[i]).2
        have hrs3 : (atPush (co t)).regions (ghosts m0 vs3) = frameReg m0 :: [(sl, 16)] := rfl
        have bs : ((atPush (co t)).envAt k (ghosts m0 vs3) st1.data).base 1 = sl := base_at (i := 0) hrs3 rfl
        refine P1.want H (psIn g m0) hp (c := (V.ptr, 16 * V.cap)) (push_ok t ht).1 (stay_in sPush rfl) hrs3 (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact s3) (List.pairwise_singleton _ _) hpc1 (fun p hp' ↦ ?_) (kept_words W1 H hrs3 rfl rfl rfl)
          (fun _ h ↦ by cases h) (fun p hp' ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (.inr ⟨List.mem_append_right _ (List.mem_append_left _ (vb hV ▸ List.mem_singleton_self _)), hn⟩) (fun w hw p hp' b' n' hb' ↦ ?_) hs1
          ⟨fun st4 G4 hs4 hlv4 ↦ ?_, fun st4 G4 _ _ ↦ ?_, trivial⟩
        · rcases List.mem_append.mp hp' with hp' | hp'
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
            rcases hp' with rfl | rfl | rfl
            exacts [g1, g2, g3]
          · exact vec_regs G' ((P1.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs3 0).symm) rfl rfl rfl rfl rfl rfl p hp'
        · rw [List.mem_singleton.mp hp']
          show BinOp.add.apply .W64 V.ptr (BinOp.shl.apply .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 4)) = Env.base _ 1 + BitVec.ofInt 64 0
          rw [bs, shl4, add64, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        · have : p = (1, 0, 16) := by
            simp only [wPush, List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl
            exacts [List.mem_singleton.mp hp', (by cases hp')]
          subst this
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (sl, 16) = some (b', n') from hb'))
          exact in3
        · obtain ⟨P4, -⟩ := hlv4 rfl
          obtain ⟨-, f4, q4, r4, -, w4⟩ := G4.live rfl
          refine keep hV hn hroom hlt P1 X1 (G4.stop _ rfl) P4 (W1.keep f4 rfl rfl rfl c1) ⟨⟨r4.2.1, r4.2.2.1.trans ?_, r4.2.2.2.1, r4.2.2.2.2.1, r4.2.2.2.2.2.1⟩, fun r hr ↦ mem_of_allOf r4 (a := (r, .var 20)) (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩)))⟩ r4.1
            (fun u hu hx' ↦ q4 u hu fun p hp' b n' hb hx2 ↦ ?_) (word_nat hbd.1 (w4.1 sl 16 rfl)) (word_nat hbd.2 (w4.2.1 sl 16 rfl)) hs4
          · show BinOp.add.apply .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 1) = _
            rw [add64, ← BitVec.ofNat_add]
          · rw [List.mem_singleton.mp hp'] at hb hx2
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (sl, 16) = some (b, n') from hb))
            exact hx' ((inRange_iff s3.noWrap).mpr (by simp only at hx2 ⊢; omega))
        · have h1 : (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 V.cap)) = false := G4.conds.1
          rw [eq_dec, decide_eq_false (fun h ↦ hfull (by have := congrArg BitVec.toNat h; rwa [ofNat_word (by omega), ofNat_word (by omega)] at this))] at h1
          exact absurd h1 (by decide)

set_option maxHeartbeats 2000000 in
/-- **The loops over a tree's runs**: from the head with `i` runs read, of which none was kept, to the `Vec` of those that are kept. -/
theorem first (H : Home') (hp : Placed productsCode k) (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hre' : RustReallocSpec rt Sr) (hSr : Sr + 3184 ≤ S) (hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live) {t : Nat} (ht : t < 3) {n : Nat} {a : BitVec 64}
    {rs : List (Nat × Nat)} (Q : Src hold h0 n a rs) (h13 : reg h0 .r13 = BitVec.ofNat 64 (2 ^ 59)) (hL : within [(40, 64), (96, 104)] L = true) (stop : ∀ st', ProductsRefused k s0 st' → R st')
    (cont : ∀ st' σ'' V, st'.pc = Host.addrOf (k + (co t).fin) → Path' L hold h0 lines (depth m0) l1 (V.block 16 ++ l2) σ'' pv sp bytes st'.data → (t < 2 → reg st'.data .rsi = BitVec.ofNat 64 n ∧ reg st'.data .rdi = maskOf n) →
      reg st'.data .rax = V.ptr → reg st'.data (co t).len = BitVec.ofNat 64 (coarsen rs n).length → reg st'.data .r8 = BitVec.ofNat 64 V.cap → Vc V (coarsen rs n) st'.data.dmem → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    ∀ j i, i + j = rs.length → coarsen (rs.take i) n = [] → ∀ st σ', st.pc = Host.addrOf (k + (co t).head) → Path' L hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data → Wd (co t) m0 n (a + BitVec.ofNat 64 (16 * rs.length)) st.data →
      reg st.data .rcx = a + BitVec.ofNat 64 (16 * i) → reg st.data .rax = BitVec.ofNat 64 (16 * j) → reg st.data .rsi = BitVec.ofNat 64 n → reg st.data .rdi = maskOf n → Reaches s0 st → Eventually (step1 Host.exe) R st := by
  obtain ⟨c1, c2, c3, -, c5, c6, -, -⟩ := co_ok t ht
  have hstay := runs_stay t ht
  simp only [Bool.and_eq_true] at hstay
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨sRun, sNone⟩, sOk⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, sNull, -⟩ := hstay
  let e := a + BitVec.ofNat 64 (16 * rs.length)
  intro j
  induction j with
  | zero =>
    intro i hij h0' st σ' hpc P W hcx hax hsi hdi hs
    obtain rfl : i = rs.length := by omega
    rw [List.take_length] at h0'
    let vs := gh 0 0 e n (0, 0) 0 0 0 0 0 0 0
    have hrs : (atNone (co t)).regions (ghosts m0 vs) = frameReg m0 :: [] := rfl
    refine P.want H (psIn g m0) hp (c := (0, 0)) (run_ok t ht).2 (stay_in sNone rfl) hrs (fun _ h ↦ by cases h) .nil hpc (fun p hp' ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
      (fun _ h ↦ by cases h) (.inl rfl) (fun w hw p hp' ↦ by rw [List.mem_singleton.mp hw] at hp'; cases hp') hs ⟨fun st1 G1 hs1 hlv ↦ ?_, trivial⟩
    · simp only [atNone, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl
      exacts [(P.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm, hax, hsi, hdi]
    · obtain ⟨P1, -⟩ := hlv rfl
      obtain ⟨-, -, -, r1, -, -⟩ := G1.live rfl
      have rf : ∀ x ∈ finR (co t) (.lit 8) (.lit 0) (.lit 0), reg st1.data x.1 = x.2.eval ((atNone (co t)).envAt k (ghosts m0 vs) st.data) := fun x hx ↦ mem_of_allOf r1 (List.mem_append_right _ hx)
      refine cont st1 σ' ⟨8, 0⟩ (G1.stop _ rfl) P1 (fun h2 ↦ ?_) (rf _ (.head _)) ?_ (rf _ (.tail _ (.tail _ (.head _)))) ?_ hs1
      · interval_cases t <;> exact ⟨r1.1, r1.2.1⟩
      · rw [h0']; exact rf _ (.tail _ (.head _))
      · rw [h0']
        exact ⟨⟨by unfold NoWrap; decide, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩, Nat.le_refl 0, by decide, by decide⟩
  | succ j ih =>
    intro i hij h0' st σ' hpc P W hcx hax hsi hdi hs
    have hi : i < rs.length := by omega
    have few := Q.few
    obtain ⟨s1, bm, -, b1, b2⟩ := src_at H Q P hi
    have hsm := Q.small _ (List.getElem_mem hi)
    have hbd := up_lt hsm.1 hsm.2 Q.shift
    have hnext : coarsen (rs.take (i + 1)) n = if (up n rs[i]).1 < (up n rs[i]).2 then [up n rs[i]] else [] := by rw [List.take_succ_eq_append_getElem hi, coarsen_append, h0', List.nil_append]
    have hq : a + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 16 = a + BitVec.ofNat 64 (16 * (i + 1)) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact congrArg (fun n ↦ a + BitVec.ofNat 64 n) (by omega)
    have hsy : "malloc" ∈ runtimeSyms := by decide +kernel
    let q := a + BitVec.ofNat 64 (16 * i)
    let vs := gh q (gotAddr "malloc") e n rs[i] (16 * (j + 1)) 0 0 0 0 0 0
    have hrs : (atRun (co t)).regions (ghosts m0 vs) = frameReg m0 :: [(q, 16), (gotAddr "malloc", 8)] := rfl
    have bq : ((atRun (co t)).envAt k (ghosts m0 vs) st.data).base 1 = q := base_at (i := 0) hrs rfl
    have bg : ((atRun (co t)).envAt k (ghosts m0 vs) st.data).base 2 = gotAddr "malloc" := base_at (i := 1) hrs rfl
    have got := got_seen H P.kept hsy
    have inq : ∀ u, InRange q 16 u → InRange a (16 * rs.length) u := fun u hu ↦ by
      have lb := own_live P.kept bm
      have h5 := lb.2.2.2.2.2
      simp only at h5
      have h6 := (inRange_iff s1.noWrap).mp hu
      rw [toNat_add_ofNat _ _ (by omega)] at h6
      exact (inRange_iff lb.2.1).mpr (by simp only; omega)
    refine P.want H (psIn g m0) hp (c := (0, 0)) (run_ok t ht).1 (stay_in sRun rfl) hrs (fun r hr ↦ ?_) (List.pairwise_pair.mpr (Fragment.apart_of_disjoint (Nat.succ_pos 15) (Nat.succ_pos 7) s1.noWrap got.noWrap fun u h1 h2 ↦ ?_)) hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_)
      (fun p hp' ↦ by rw [List.mem_singleton.mp hp']; exact bg) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (.inl rfl) (fun w hw p hp' ↦ ?_) hs ⟨fun st1 G1 hs1 _ ↦ ?_, fun st1 G1 hs1 hlv ↦ ?_, fun st1 G1 hs1 hlv ↦ ?_, trivial⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      exacts [s1, got]
    · have h3 : (u - gotAddr "malloc").toNat < 8 := h2
      exact P.kept.run.1.2.2.2.1 _ (P.kept.own.live _ bm) "malloc" hsy _ h3 (by rw [eq_add_off]; exact inq u h1)
    · simp only [atRun, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl
      exacts [(P.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm, hcx.trans (bq.symm.trans (BitVec.add_zero _).symm), hax, hsi, hdi]
    · simp only [atRun, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl
      · rw [bq]; exact b1
      · rw [bq]; exact b2
      · rw [bg, BitVec.add_zero]; exact got_label P.kept hsy
    · simp only [wRun, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> cases hp'
    · have h1 := (zero_eval (env := (atRun (co t)).envAt k (ghosts m0 vs) st.data) (x := .var 25)).symm.trans G1.conds.1
      have h2 := congrArg BitVec.toNat (show BitVec.ofNat 64 (16 * (j + 1)) = 0 from of_decide_eq_true h1)
      rw [ofNat_word (by omega)] at h2
      exact absurd h2 (by simp)
    · have hsk := (skip_eval (env := (atRun (co t)).envAt k (ghosts m0 vs) st.data) hsm.1 hsm.2 Q.shift rfl rfl rfl rfl).symm.trans G1.conds.1
      have hlt : ¬ (up n rs[i]).1 < (up n rs[i]).2 := fun h ↦ by rw [decide_eq_true h] at hsk; exact absurd hsk (by decide)
      obtain ⟨P1, -⟩ := hlv rfl
      obtain ⟨-, f1, -, r1, -, -⟩ := G1.live rfl
      refine ih (i + 1) (by omega) (by rw [hnext, ite_eq_right hlt]) st1 σ' (G1.stop _ rfl) P1 (W.keep f1 rfl rfl rfl c1) (r1.1.trans ?_) (r1.2.1.trans ?_) r1.2.2.1 r1.2.2.2.1 hs1
      · show Env.base _ 1 + BitVec.ofInt 64 16 = _
        rw [bq]; exact hq
      · show BinOp.add.apply .W64 (BitVec.ofNat 64 18446744073709551600) (BitVec.ofNat 64 (16 * (j + 1))) = _
        rw [add64, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_comm, BitVec.add_assoc, show BitVec.ofNat 64 16 + BitVec.ofNat 64 18446744073709551600 = 0#64 by decide, BitVec.add_zero]
    · have hsk := (skip_eval (env := (atRun (co t)).envAt k (ghosts m0 vs) st.data) hsm.1 hsm.2 Q.shift rfl rfl rfl rfl).symm.trans G1.conds.1
      have hlt : (up n rs[i]).1 < (up n rs[i]).2 := by
        by_contra h
        rw [decide_eq_false h] at hsk; exact absurd hsk (by decide)
      obtain ⟨P1, -⟩ := hlv rfl
      obtain ⟨-, f1, -, r1, -, -⟩ := G1.live rfl
      have W1 := W.keep f1 rfl rfl rfl c1
      have hst := G1.stop _ rfl
      refine Path.malloc H (psIn g m0) hmal hSr hop P1 hst.1 (n := 64) (by rw [r1.1]; rfl) (by decide) hs1 fun st2 σ2 l2' hc P2 ha ↦ ?_
      rcases hc with ⟨hx, rfl, why⟩ | ⟨hx, hal, rfl⟩
      · exact refused (c := st1) H hp ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (first_ok t ht).2 sNull rfl rfl rfl rfl rfl (.head _) P2 (ha.pc.trans hst.2) hx why ha.answered c3 hst.2 (run_calls t ht).1 rfl stop
      · let V : Buf := ⟨reg st2.data .rax, 4⟩
        have vb : V.block 16 = [(V.ptr, 64)] := rfl
        have vm : (V.ptr, 64) ∈ l1 ++ pv.block 1 ++ (V.block 16 ++ l2) := List.mem_append_right _ (.head _)
        have hn' : (V.ptr, 64) ∉ hold := fun h ↦ by
          have h2 := (List.nodup_cons.mp (List.perm_middle.nodup_iff.mp (own_nodup P2.kept))).1
          exact h2 ((List.mem_append.mp (P1.sub _ h)).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _))
        have s3 := own_seen H P2.kept vm
        let vs3 := gh V.ptr 0 e n (0, 0) 0 (q + BitVec.ofNat 64 16) 0 0 0 (up n rs[i]).1 (up n rs[i]).2
        have hrs3 : (atOk (co t)).regions (ghosts m0 vs3) = frameReg m0 :: [(V.ptr, 64)] := rfl
        have bs : ((atOk (co t)).envAt k (ghosts m0 vs3) st2.data).base 1 = V.ptr := base_at (i := 0) hrs3 rfl
        have W2 := W1.keep ha.frame rfl rfl rfl c1
        have p0 : (Sym.ptr 1 0).eval ((atOk (co t)).envAt k (ghosts m0 vs3) st2.data) = V.ptr := by
          show Env.base _ 1 + BitVec.ofInt 64 0 = _
          rw [bs, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        refine P2.want H (psIn g m0) hp (c := (V.ptr, 64)) (first_ok t ht).1 (stay_in sOk rfl) hrs3 (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact s3) (List.pairwise_singleton _ _) (ha.pc.trans hst.2) (fun p hp' ↦ ?_) (kept_words W2 H hrs3 rfl rfl rfl)
          (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (.inr ⟨List.mem_append_right _ (.head _), hn'⟩) (fun w hw p hp' b' n' hb' ↦ ?_) ha.reach ⟨fun st4 G4 _ _ ↦ ?_, fun st4 G4 hs4 hlv4 ↦ ?_, trivial⟩
        · simp only [atOk, List.mem_cons, List.not_mem_nil, or_false] at hp'
          rcases hp' with rfl | rfl | rfl | rfl | rfl
          · exact (P2.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs3 0).symm
          · exact p0.symm
          · exact ((ha.regs _ c5).trans r1.2.1).trans (lo_eval (by omega) Q.shift rfl rfl rfl)
          · exact ((ha.regs .r12 rfl).trans r1.2.2.1).trans (hi_eval hsm.2 Q.shift rfl rfl)
          · exact ((ha.regs _ c6).trans r1.2.2.2.1).trans (by show Env.base _ 1 + BitVec.ofInt 64 16 = _; rw [bq]; rfl)
        · have : p = (1, 0, 16) := by
            simp only [wOk, List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl
            exacts [(by cases hp'), List.mem_singleton.mp hp']
          subst this
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (V.ptr, 64) = some (b', n') from hb'))
          exact fun _ h ↦ h
        · have h1 := (zero_eval (env := (atOk (co t)).envAt k (ghosts m0 vs3) st2.data) (x := .ptr 1 0)).symm.trans G4.conds.1
          exact absurd (p0.symm.trans (of_decide_eq_true h1)) hx
        · obtain ⟨P4, -⟩ := hlv4 rfl
          obtain ⟨-, f4, -, r4, -, w4⟩ := G4.live rfl
          have es : coarsen (rs.take (i + 1)) n = [up n rs[i]] := by rw [hnext, ite_eq_left hlt]
          have hw := (own_live P2.kept vm).2.1
          refine second H hp hre hre' hSr hop ht Q h13 hL stop (fun st5 σ5 V5 p5 P5 _ G5 X5 s5 ↦ cont st5 σ5 V5 p5 P5 (fun h2 ↦ ?_) G5.rax G5.len G5.cap X5 s5) j (i + 1) (by omega) st4 σ2 V (G4.stop _ rfl) P4 (Nat.succ_pos 3) hn' (W2.keep f4 rfl rfl rfl c1) ?_ (r4.1.trans hq) ?_ hs4
          · have := G5.sh
            have h3 := G5.ma
            interval_cases t <;> exact ⟨this, h3⟩
          · rw [es]
            exact ⟨⟨r4.2.1.trans p0, r4.2.2.1, r4.2.2.2.1, r4.2.2.2.2.1, r4.2.2.2.2.2.1⟩, fun r hr ↦ mem_of_allOf r4 (a := (r, .var 20)) (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩)))⟩
          · rw [es]
            have w0 := w4.1 V.ptr 64 rfl
            rw [BitVec.add_zero] at w0
            refine ⟨⟨by unfold NoWrap at hw ⊢; simp only at hw; show _ + 16 * 1 ≤ _; omega, fun u hu ↦ ?_⟩, (by decide : 1 ≤ 4), hx, hal 3 (by decide) (by decide)⟩
            obtain rfl : u = 0 := by simpa using hu
            refine ⟨?_, ProverAsm.Bus.X64.usizeAt_of_wordAt (word_nat hbd.2 (w4.2.1 V.ptr 64 rfl)) hbd.2⟩
            show UsizeAt _ (V.ptr + BitVec.ofNat 64 0) _
            rw [BitVec.add_zero]
            exact ProverAsm.Bus.X64.usizeAt_of_wordAt (word_nat hbd.1 w0) hbd.1

end

#guard_axioms second
#guard_axioms first

end ProverAsm.Bus.X64.Products.Two
