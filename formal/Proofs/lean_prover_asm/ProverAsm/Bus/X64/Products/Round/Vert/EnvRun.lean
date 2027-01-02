module

public import ProverAsm.Bus.X64.Products.Round.Vert.TaskLoop
public import ProverAsm.Bus.X64.Products.Round.Vert.EnvCuts
public import ProverAsm.Bus.X64.Products.Round.Vert.Coarsen
import ProverAsm.Bus.X64.Products.Kit.Cmp
import ProverAsm.Bus.X64.Products.Two.LoopFacts
import ProverAsm.Bus.X64.Products.Round.WeightsFacts
import ProverAsm.Bus.X64.LayoutTables.Pair.Facts
import ProverAsm.Heavy

/-!
# The vertical fold: the environment

`env_run`: from 7613: the challenge is stored eight times, the three trees' runs are coarsened, and the environment's words are at 2128. With more than 256 folded groups the job goes to the pool (7685), else the tasks run here (7718).
-/

namespace ProverAsm.Bus.X64.Products.Vert

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame ProverAsm.Bus.X64.Products.Build ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Callees
open ProverAsm.Bus.X64.Coarsen (CoarsenAbort)
open ProverAsm.Bus.X64.Products.Two (allOf_intro)
open LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-- The ranges of the frame that this code writes. -/
def wrD : List (Nat × Nat) := [(672, 744), (992, 1064), (1344, 1368), (1472, 1664), (2128, 2184)]

/-- The blocks of the three coarsened runs. -/
def coarseB (cs : Nat → Buf) : List (BitVec 64 × Nat) := (cs 2).block 16 ++ ((cs 1).block 16 ++ (cs 0).block 16)

/-- **The environment that this code writes**: the coarsened runs `cs` at 992, the challenge at 1472, the addresses at 2128. -/
structure EnvWords (m0 : MachineData) (cs : Nat → Buf) (ones : Nat → List (Nat × Nat)) (c : E) (m : MachineData) : Prop where
  runs : ∀ t < 3, (cs t).At m.dmem (gf m0 (992 + 24 * t)) (ProverAsm.Model.Gkr.coarsen (ones t) 1).length ∧ RangesAt m.dmem (cs t).ptr (ProverAsm.Model.Gkr.coarsen (ones t) 1)
  challenge : X8At m.dmem (gf m0 1472) fun _ ↦ c
  words : ∀ i < 7, FW m0 m (2128 + 8 * i) (gf m0 (envO.getD i 0)).toNat

/-- The words of a `Vec` at `o` of the frame. -/
def VecW (m0 m : MachineData) (o : Nat) (c : Buf) (n : Nat) : Prop := FW m0 m o c.cap ∧ FW m0 m (o + 8) c.ptr.toNat ∧ FW m0 m (o + 16) n

/-- What holds of a `Vec`'s buffer besides its words. -/
def VecOk' (c : Buf) (n : Nat) : Prop := n ≤ c.cap ∧ c.cap < 2 ^ 63 ∧ c.ptr ≠ 0 ∧ c.ptr.toNat % 8 = 0

end

public section

theorem vec_words {m0 m : MachineData} {o : Nat} {c : Buf} {n : Nat} (h : c.At m.dmem (gf m0 o) n) : VecW m0 m o c n ∧ VecOk' c n := by
  have key : ∀ {i v : Nat}, UsizeAt m.dmem (off (gf m0 o) i) v → FW m0 m (o + i) v := fun {i v} h ↦ by
    have := ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt h
    rwa [show off (gf m0 o) i = gf m0 (o + i) from (gf_add m0 o i).symm] at this
  exact ⟨⟨ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt h.cap, key h.ptr, key h.len⟩, h.le, h.small, h.ne, h.aligned⟩

theorem vec_at {m0 m : MachineData} {o : Nat} {c : Buf} {n : Nat} (h : VecW m0 m o c n) (h' : VecOk' c n) : c.At m.dmem (gf m0 o) n := by
  obtain ⟨h1, h2, h3, h4⟩ := h'
  have key : ∀ {i v : Nat}, v < 2 ^ 64 → FW m0 m (o + i) v → UsizeAt m.dmem (off (gf m0 o) i) v := fun {i v} hv h ↦ by
    rw [show off (gf m0 o) i = gf m0 (o + i) from (gf_add m0 o i).symm]
    exact ProverAsm.Bus.X64.usizeAt_of_wordAt h hv
  exact ⟨ProverAsm.Bus.X64.usizeAt_of_wordAt h.1 (by omega), key c.ptr.isLt h.2.1, key (by omega) h.2.2, h1, h2, h3, h4⟩

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 : MachineData} {k : Nat} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat}
  {Q : MachineState → Prop} {own hold : List (BitVec 64 × Nat)} {d0 : DataMem}

local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0
local notation "Hold'" => Hold rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0 wrV hold d0 lines

/-- **The runs at RSI are coarsened**, from the call to its return. -/
theorem coarse_call (H : Home') (hspec : CoarsenAbort rt Sr) (hSr : Sr + 3184 ≤ S) {ones : List (Nat × Nat)} {op : BitVec 64} (P : Hold' (depth m0 + 8) own σ' st.data) {i : Nat} (hst : (coarsenC i).Ok (envA.envAt k (ghosts m0 []) st.data) k st)
    (hdi : reg st.data .rdi = gf m0 1344) (hsi : reg st.data .rsi = op) (hdx : reg st.data .rdx = BitVec.ofNat 64 ones.length) (hr : RangesAt st.data.dmem op ones) (hn : ones.length + 1 < 2 ^ 52)
    (hb : ones.length ≠ 0 → ∃ b ∈ own, b.1 = op ∧ 16 * ones.length ≤ b.2) (hs : Reaches s0 st) (stop : ∀ st', ProductsRefused k s0 st' → Q st')
    (cont : ∀ st' σ'' (c : Buf), st'.pc = Host.addrOf (k + i) → Hold' (depth m0) (c.block 16 ++ own) σ'' st'.data → FrSame m0 [(1344, 1368)] st.data.dmem st'.data.dmem → OwnSame own st.data.dmem st'.data.dmem →
      VecW m0 st'.data 1344 c (ProverAsm.Model.Gkr.coarsen ones 1).length → VecOk' c (ProverAsm.Model.Gkr.coarsen ones 1).length → RangesAt st'.data.dmem c.ptr (ProverAsm.Model.Gkr.coarsen ones 1) → Reaches s0 st' → Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  obtain ⟨g1, g2⟩ := hst
  refine P.coarsen H hspec hSr g1 hdi (by decide) (by rw [hdx, BitVec.toNat_ofNat]; omega) (by rw [hsi]; exact hr) hn (by rw [hsi]; exact hb) (by decide) hs stop fun st' σ'' c p1 P1 f1 _ o1 a1 r1 s1 ↦ ?_
  obtain ⟨v1, v2⟩ := vec_words a1
  exact cont st' σ'' c (p1.trans g2) P1 f1 o1 v1 v2 r1 s1

omit [Host] in
/-- Runs in a block that stays. -/
theorem runs_keep {own : List (BitVec 64 × Nat)} {d d' : DataMem} (ho : OwnSame own d d') {c : Buf} {rs : List (Nat × Nat)} (hb : ∀ x ∈ c.block 16, x ∈ own) (hl : rs.length ≤ c.cap) (h : RangesAt d c.ptr rs) : RangesAt d' c.ptr rs :=
  Ag.ranges h (Buf.ag (b := c) (z := 16) ho hb hl)

omit [Host] in
theorem VecW.keep {m m' : MachineData} {o n : Nat} {c : Buf} {L : List (Nat × Nat)} (h : VecW m0 m o c n) (hf : FrSame m0 L m.dmem m'.dmem) (h1 : (clear L o && clear L (o + 8) && clear L (o + 16)) = true) (ho : o + 24 ≤ 3072) : VecW m0 m' o c n := by
  simp only [Bool.and_eq_true] at h1
  exact ⟨hf.word h1.1.1 (by omega) h.1, hf.word h1.1.2 (by omega) h.2.1, hf.word h1.2 (by omega) h.2.2⟩

omit [Host] in
theorem nat64 {v : Nat} (h : v < 2 ^ 64) : (BitVec.ofNat 64 v).toNat = v := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

omit [Host] in
/-- The words of a `Vec` as a walk has them. -/
theorem VecW.bv {m : MachineData} {o n : Nat} {c : Buf} (h : VecOk' c n) : VecW m0 m o c n ↔ FW m0 m o (BitVec.ofNat 64 c.cap).toNat ∧ FW m0 m (o + 8) c.ptr.toNat ∧ FW m0 m (o + 16) (BitVec.ofNat 64 n).toNat := by
  obtain ⟨h1, h2, -⟩ := h
  rw [nat64 (by omega), nat64 (by omega)]
  rfl

omit [Host] in
/-- Runs in a block that stays, given by its bytes. -/
theorem ranges_own {own : List (BitVec 64 × Nat)} {d d' : DataMem} (ho : OwnSame own d d') {op : BitVec 64} {rs : List (Nat × Nat)} (hb : rs.length ≠ 0 → ∃ b ∈ own, b.1 = op ∧ 16 * rs.length ≤ b.2) (h : RangesAt d op rs) : RangesAt d' op rs :=
  Ag.ranges h fun i hi ↦ by
    obtain ⟨b, hm, rfl, hl⟩ := hb (by omega)
    exact ho b hm _ (inRange_lt' (by omega))

/-- What a walk that writes the frame alone keeps of the held blocks. -/
theorem walk_same (H : Home') {d : DataMem} {m : MachineData} {f : Nat} (hk : KeptAt rt S σ T pool wp tb cell sc f (taken g) (g.regions m0) m0 σ' lines own m) {P : BitVec 64 → Prop} (hP : ∀ q, P q)
    (h : ∀ q, ¬ scratchRet m0 S q → P q → d.get? q = m.dmem.get? q) : OwnSame own m.dmem d := fun _ hb q hq ↦ h q (hk.own_stk H hb hq) (hP q)

set_option maxHeartbeats 4000000 in
/-- **The environment** (7613 to 7685 or 7718). `ops t`, `ones t`: the runs of ones of the tree `t`; `n`: the numbers of the folded groups; `N`: that of the tasks. -/
theorem env_run (H : Home') (hp : Placed productsCode k) (hspec : CoarsenAbort rt Sr) (hSr : Sr + 3184 ≤ S) {ops : Nat → BitVec 64} {ones : Nat → List (Nat × Nat)} {n : Nat → Nat} {N : Nat} {c : E} (P : Hold' (depth m0) own σ' st.data)
    (hpc : st.pc = Host.addrOf (k + 7613)) (hc : EsAt st.data.dmem (gf m0 2256) [c]) (hl : ∀ t < 3, (ones t).length + 1 < 2 ^ 52) (hN : N < 2 ^ 64) (hn : ∀ u < 3, n u < 2 ^ 52)
    (w0 : FW m0 st.data 160 (ops 0).toNat ∧ FW m0 st.data 224 (ones 0).length) (w1 : FW m0 st.data 1280 (ops 1).toNat ∧ FW m0 st.data 1288 (ones 1).length) (w2 : FW m0 st.data 1320 (ops 2).toNat ∧ FW m0 st.data 1328 (ones 2).length)
    (wn : ∀ u < 3, FW m0 st.data (1416 + 8 * u) (n u)) (wN : FW m0 st.data 664 N) (hr : ∀ t < 3, RangesAt st.data.dmem (ops t) (ones t)) (hb : ∀ t < 3, (ones t).length ≠ 0 → ∃ b ∈ own, b.1 = ops t ∧ 16 * (ones t).length ≤ b.2)
    (hs : Reaches s0 st) (stop : ∀ st', ProductsRefused k s0 st' → Q st')
    (cont : ∀ st' σ'' (cs : Nat → Buf), (st'.pc = Host.addrOf (k + 7718) ∧ n 0 + n 1 + n 2 ≤ 256 ∨ st'.pc = Host.addrOf (k + 7685) ∧ 256 < n 0 + n 1 + n 2) → Hold' (depth m0) (coarseB cs ++ own) σ'' st'.data → EnvWords m0 cs ones c st'.data →
      reg st'.data .r14 = BitVec.ofNat 64 N → FrSame m0 wrD st.data.dmem st'.data.dmem → OwnSame own st.data.dmem st'.data.dmem → Reaches s0 st' → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have l0 := hl 0 (by decide)
  have l1 := hl 1 (by decide)
  have l2 := hl 2 (by decide)
  -- The challenge, and the first tree's runs.
  let vs1 : List (BitVec 64) := [0, 0, Round.limbWord c 0, Round.limbWord c 1, Round.limbWord c 2, ops 0, BitVec.ofNat 64 (ones 0).length]
  have hrs1 : wide.regions (ghosts m0 vs1) = frameReg m0 :: [] := rfl
  refine P.walk H hp wide_ok (bs := [(1472, 32), (1504, 32), (1536, 32), (1568, 32), (1600, 32), (1632, 32)]) (bd := []) (fs := [(160, .var 23), (224, .var 24)]) (ms := [fw 2256 (.var 20), fw 2264 (.var 21), fw 2272 (.var 22)])
    ⟨rfl, rfl, (List.append_nil _).symm, by decide⟩ hrs1 (fun _ h ↦ by cases h) .nil hpc trivial ⟨w0.1, by show FW m0 _ _ (BitVec.ofNat 64 _).toNat; rw [nat64 (by omega)]; exact w0.2, trivial⟩ (fun w hw ↦ ?_) trivial trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
    (c := (0, 0)) (.inl rfl) (fun w hw q hq ↦ by rw [List.mem_singleton.mp hw] at hq; cases hq) hs ⟨fun st1 G1 s1 hlv ↦ ?_, trivial⟩
  · have lw : ∀ j : Fin 3, ByteWord st.data.dmem (gf m0 (2256 + 8 * j.val)) 8 (Round.limbWord c j) := fun j ↦ by rw [gf_add]; exact Round.limb_word hc j
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact frame_in (k := k) (st := ⟨st.data, 0⟩) H hrs1 (lw 0)
    · exact frame_in (k := k) (st := ⟨st.data, 0⟩) H hrs1 (lw 1)
    · exact frame_in (k := k) (st := ⟨st.data, 0⟩) H hrs1 (lw 2)
  obtain ⟨P1, m1⟩ := hlv rfl
  obtain ⟨-, f1, -, r1, x1, -⟩ := G1.live rfl
  obtain ⟨-, a1, a2, a3, -⟩ := r1
  have o1 : OwnSame own st.data.dmem st1.data.dmem := walk_same H P.kept (fun _ ↦ fun h ↦ absurd rfl h) m1
  have ch1 : X8At st1.data.dmem (gf m0 1472) fun _ ↦ c := Round.x8_of_words fun h hh j i ↦ by
    have hi : 12 * h + (4 * j.val + i.val) < 24 := by omega
    have := mem_of_allOf x1 (List.mem_map.mpr ⟨12 * h + (4 * j.val + i.val), List.mem_range.mpr hi, rfl⟩)
    dsimp only at this
    rw [show (12 * h + (4 * j.val + i.val)) / 4 % 3 = j.val by omega, show 1472 + 8 * (12 * h + (4 * j.val + i.val)) = 1472 + (96 * h + (32 * j.val + 8 * i.val)) by omega, gf_add] at this
    have e : (Sym.var (20 + j.val)).eval (wide.envAt k (ghosts m0 vs1) st.data) = Round.limbWord c j := by fin_cases j <;> rfl
    rwa [e] at this
  have mono : ∀ {L : List (Nat × Nat)} {d d' : DataMem}, FrSame m0 L d d' → ((L.all fun r ↦ Nat.ble r.2 r.1 || wrD.any fun r' ↦ Nat.ble r'.1 r.1 && Nat.ble r.2 r'.2) = true) → FrSame m0 wrD d d' := fun h h' ↦ h.mono h'
  have F1 : FrSame m0 wrD st.data.dmem st1.data.dmem := mono f1 (by decide)
  refine coarse_call H hspec hSr P1 (G1.stop _ rfl) (a1.trans (frame_ptr H hrs1 1344)) a2 a3 (ranges_own o1 (hb 0 (by decide)) (hr 0 (by decide))) l0 (hb 0 (by decide)) s1 stop fun st2 σ2 c0 p2 P2 f2 o2 v0 k0 q0 s2 ↦ ?_
  have F2 := F1.into f2 (L1 := [(1344, 1368)]) (by decide)
  have O2 := o1.trans o2
  have ch2 : X8At st2.data.dmem (gf m0 1472) fun _ ↦ c := Round.x8_keep ch1 (f2.ag (by decide) (by decide))
  -- The second tree's runs.
  have b0 := (VecW.bv k0).mp v0
  let vs2 : List (BitVec 64) := [0, 0, BitVec.ofNat 64 c0.cap, c0.ptr, BitVec.ofNat 64 (ProverAsm.Model.Gkr.coarsen (ones 0) 1).length, ops 1, BitVec.ofNat 64 (ones 1).length]
  have hrs2 : one1.regions (ghosts m0 vs2) = frameReg m0 :: [] := rfl
  refine P2.walk H hp one1_ok (bs := [(992, 16), (672, 16)]) (bd := []) (fs := [(1344, .var 20), (1352, .var 21), (1360, .var 22), (1280, .var 23), (1288, .var 24)]) (ms := []) ⟨rfl, rfl, (List.append_nil _).symm, by decide⟩ hrs2 (fun _ h ↦ by cases h) .nil p2 trivial
    ⟨b0.1, b0.2.1, b0.2.2, F2.word (by decide) (by decide) w1.1, by show FW m0 _ _ (BitVec.ofNat 64 _).toNat; rw [nat64 (by omega)]; exact F2.word (by decide) (by decide) w1.2, trivial⟩ (fun _ h ↦ by cases h) trivial trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
    (c := (0, 0)) (.inl rfl) (fun w hw q hq ↦ by rw [List.mem_singleton.mp hw] at hq; cases hq) s2 ⟨fun st3 G3 s3 hlv ↦ ?_, trivial⟩
  obtain ⟨P3, m3⟩ := hlv rfl
  obtain ⟨-, f3, -, r3, x3, -⟩ := G3.live rfl
  obtain ⟨-, d1, d2, d3, -⟩ := r3
  have o3 : OwnSame (c0.block 16 ++ own) st2.data.dmem st3.data.dmem := walk_same H P2.kept (fun _ ↦ fun h ↦ absurd rfl h) m3
  have F3 := F2.into f3 (L1 := [(672, 696), (992, 1016)]) (by decide)
  have O3 := O2.trans (o3.sub fun _ ↦ List.mem_append_right _)
  have w672 : VecW m0 st3.data 672 c0 (ProverAsm.Model.Gkr.coarsen (ones 0) 1).length := (VecW.bv k0).mpr ⟨x3.1, x3.2.1, x3.2.2.1⟩
  have ch3 : X8At st3.data.dmem (gf m0 1472) fun _ ↦ c := Round.x8_keep ch2 (f3.ag (by decide) (by decide))
  have q3 := runs_keep o3 (c := c0) (fun _ ↦ List.mem_append_left _) k0.1 q0
  have up0 : ∀ {op : BitVec 64} {l : Nat}, (l ≠ 0 → ∃ b ∈ own, b.1 = op ∧ 16 * l ≤ b.2) → l ≠ 0 → ∃ b ∈ c0.block 16 ++ own, b.1 = op ∧ 16 * l ≤ b.2 := fun h hl ↦ let ⟨b, h1, h2⟩ := h hl; ⟨b, List.mem_append_right _ h1, h2⟩
  refine coarse_call H hspec hSr P3 (G3.stop _ rfl) (d1.trans (frame_ptr H hrs2 1344)) d2 d3 (ranges_own O3 (hb 1 (by decide)) (hr 1 (by decide))) l1 (up0 (hb 1 (by decide))) s3 stop fun st4 σ4 c1 p4 P4 f4 o4 v1 k1 q1 s4 ↦ ?_
  have F4 := F3.into f4 (L1 := [(1344, 1368)]) (by decide)
  have O4 := O3.trans (o4.sub fun _ ↦ List.mem_append_right _)
  have ch4 : X8At st4.data.dmem (gf m0 1472) fun _ ↦ c := Round.x8_keep ch3 (f4.ag (by decide) (by decide))
  have q4 := runs_keep o4 (c := c0) (fun _ ↦ List.mem_append_left _) k0.1 q3
  -- The third tree's runs.
  have b1 := (VecW.bv k1).mp v1
  let vs3 : List (BitVec 64) := [0, 0, BitVec.ofNat 64 c1.cap, c1.ptr, BitVec.ofNat 64 (ProverAsm.Model.Gkr.coarsen (ones 1) 1).length, ops 2, BitVec.ofNat 64 (ones 2).length]
  have hrs3 : one2.regions (ghosts m0 vs3) = frameReg m0 :: [] := rfl
  refine P4.walk H hp one2_ok (bs := [(992, 16)]) (bd := []) (fs := [(1344, .var 20), (1352, .var 21), (1360, .var 22), (1320, .var 23), (1328, .var 24)]) (ms := []) ⟨rfl, rfl, (List.append_nil _).symm, by decide⟩ hrs3 (fun _ h ↦ by cases h) .nil p4 trivial
    ⟨b1.1, b1.2.1, b1.2.2, F4.word (by decide) (by decide) w2.1, by show FW m0 _ _ (BitVec.ofNat 64 _).toNat; rw [nat64 (by omega)]; exact F4.word (by decide) (by decide) w2.2, trivial⟩ (fun _ h ↦ by cases h) trivial trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
    (c := (0, 0)) (.inl rfl) (fun w hw q hq ↦ by rw [List.mem_singleton.mp hw] at hq; cases hq) s4 ⟨fun st5 G5 s5 hlv ↦ ?_, trivial⟩
  obtain ⟨P5, m5⟩ := hlv rfl
  obtain ⟨-, f5, -, r5, x5, -⟩ := G5.live rfl
  obtain ⟨-, e1, e2, e3, -⟩ := r5
  have o5 : OwnSame (c1.block 16 ++ (c0.block 16 ++ own)) st4.data.dmem st5.data.dmem := walk_same H P4.kept (fun _ ↦ fun h ↦ absurd rfl h) m5
  have F5 := F4.into f5 (L1 := [(696, 720), (992, 1016)]) (by decide)
  have O5 := O4.trans (o5.sub fun _ h ↦ List.mem_append_right _ (List.mem_append_right _ h))
  have w672' := (w672.keep f4 (by decide) (by decide)).keep f5 (by decide) (by decide)
  have w696 : VecW m0 st5.data 696 c1 (ProverAsm.Model.Gkr.coarsen (ones 1) 1).length := (VecW.bv k1).mpr ⟨x5.1, x5.2.1, x5.2.2.1⟩
  have ch5 : X8At st5.data.dmem (gf m0 1472) fun _ ↦ c := Round.x8_keep ch4 (f5.ag (by decide) (by decide))
  have q5 := runs_keep o5 (c := c0) (fun _ h ↦ List.mem_append_right _ (List.mem_append_left _ h)) k0.1 q4
  have q5' := runs_keep o5 (c := c1) (fun _ ↦ List.mem_append_left _) k1.1 q1
  have up1 : ∀ {op : BitVec 64} {l : Nat}, (l ≠ 0 → ∃ b ∈ own, b.1 = op ∧ 16 * l ≤ b.2) → l ≠ 0 → ∃ b ∈ c1.block 16 ++ (c0.block 16 ++ own), b.1 = op ∧ 16 * l ≤ b.2 := fun h hl ↦ let ⟨b, h1, h2⟩ := up0 h hl; ⟨b, List.mem_append_right _ h1, h2⟩
  refine coarse_call H hspec hSr P5 (G5.stop _ rfl) (e1.trans (frame_ptr H hrs3 1344)) e2 e3 (ranges_own O5 (hb 2 (by decide)) (hr 2 (by decide))) l2 (up1 (hb 2 (by decide))) s5 stop fun st6 σ6 c2 p6 P6 f6 o6 v2 k2 q2 s6 ↦ ?_
  have F6 := F5.into f6 (L1 := [(1344, 1368)]) (by decide)
  have O6 := O5.trans (o6.sub fun _ h ↦ List.mem_append_right _ (List.mem_append_right _ h))
  have ch6 : X8At st6.data.dmem (gf m0 1472) fun _ ↦ c := Round.x8_keep ch5 (f6.ag (by decide) (by decide))
  have q6 := runs_keep o6 (c := c0) (fun _ h ↦ List.mem_append_right _ (List.mem_append_left _ h)) k0.1 q5
  have q6' := runs_keep o6 (c := c1) (fun _ ↦ List.mem_append_left _) k1.1 q5'
  -- The environment.
  have b2 := (VecW.bv k2).mp v2
  have b0' := (VecW.bv k0).mp (w672'.keep f6 (by decide) (by decide))
  have b1' := (VecW.bv k1).mp (w696.keep f6 (by decide) (by decide))
  have nb : ∀ u < 3, FW m0 st6.data (1416 + 8 * u) (BitVec.ofNat 64 (n u)).toNat := fun u hu ↦ by
    rw [nat64 (by have := hn u hu; omega)]
    exact F6.word ((by decide : ∀ u < 3, clear wrD (1416 + 8 * u) = true) u hu) (by omega) (wn u hu)
  let vs4 : List (BitVec 64) := [0, 0, BitVec.ofNat 64 c0.cap, c0.ptr, BitVec.ofNat 64 (ProverAsm.Model.Gkr.coarsen (ones 0) 1).length, BitVec.ofNat 64 c1.cap, c1.ptr, BitVec.ofNat 64 (ProverAsm.Model.Gkr.coarsen (ones 1) 1).length,
    BitVec.ofNat 64 c2.cap, c2.ptr, BitVec.ofNat 64 (ProverAsm.Model.Gkr.coarsen (ones 2) 1).length, BitVec.ofNat 64 (n 0), BitVec.ofNat 64 (n 1), BitVec.ofNat 64 (n 2), BitVec.ofNat 64 N]
  have hrs4 : envA.regions (ghosts m0 vs4) = frameReg m0 :: [] := rfl
  have n0 := hn 0 (by decide)
  have n1 := hn 1 (by decide)
  have n2 := hn 2 (by decide)
  have few : fewC.eval (envA.envAt k (ghosts m0 vs4) st6.data) = decide (n 0 + n 1 + n 2 ≤ 256) := by
    have es : sumS.eval (envA.envAt k (ghosts m0 vs4) st6.data) = BitVec.ofNat 64 (n 2 + (n 0 + n 1)) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 (n 2)) (BinOp.apply .add .W64 (BitVec.ofNat 64 (n 0)) (BitVec.ofNat 64 (n 1))) = _
      rw [Lin.add_apply, Lin.add_apply, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    show (CmpOp.ult.apply .W64 (sumS.eval _) (BitVec.ofNat 64 256) || CmpOp.eq.apply .W64 (sumS.eval _) (BitVec.ofNat 64 256)) = _
    rw [es, cmp_ult (by omega) (by decide) rfl, cmp_eq (by omega) (by decide) rfl, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  have leaf : ∀ st7 b i, Got rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 σ6 lines (c2.block 16 ++ (c1.block 16 ++ (c0.block 16 ++ own))) envA (ghosts m0 vs4) k st6.data
      { regs := [(.rbp, .reg .rbp), (.r14, .var 32)], wr := [(720, 744), (992, 1064), (2128, 2184)], stop := some (.at i), conds := [(fewC, b)]
        words := ((List.range 9).map fun i ↦ (992 + 8 * i, .var (20 + i))) ++ (List.range 7).map fun i ↦ (2128 + 8 * i, .ptr 0 ((envO.getD i 0 + 8 : Nat) : Int)) } st7 → (b = true ∧ i = 7718 ∨ b = false ∧ i = 7685) → Reaches s0 st7 →
      Hold' (depth m0) (c2.block 16 ++ (c1.block 16 ++ (c0.block 16 ++ own))) σ6 st7.data → OwnSame (c2.block 16 ++ (c1.block 16 ++ (c0.block 16 ++ own))) st6.data.dmem st7.data.dmem → Eventually (step1 Host.exe) Q st7 := fun st7 b i G7 hbi s7 P7 o7 ↦ by
    obtain ⟨-, f7, -, r7, x7, -⟩ := G7.live rfl
    replace f7 : FrSame m0 [(720, 744), (992, 1064), (2128, 2184)] st6.data.dmem st7.data.dmem := f7
    have hfew := few.symm.trans G7.conds.1
    let cs : Nat → Buf := fun u ↦ if u = 0 then c0 else if u = 1 then c1 else c2
    have hown : coarseB cs ++ own = c2.block 16 ++ (c1.block 16 ++ (c0.block 16 ++ own)) := by
      show (c2.block 16 ++ (c1.block 16 ++ c0.block 16)) ++ own = _
      simp only [List.append_assoc]
    have W := fun i (hi : i < 9) ↦ mem_of_allOf x7 (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
    refine cont st7 σ6 cs ?_ (by rw [hown]; exact P7) ⟨fun t ht ↦ ?_, Round.x8_keep ch6 (f7.ag (by decide) (by decide)), fun i hi ↦ ?_⟩ r7.2.1 (F6.into f7 (by decide)) (O6.trans (o7.sub fun _ h ↦ List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h)))) s7
    · rcases hbi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨G7.stop _ rfl, of_decide_eq_true hfew⟩
      · exact .inr ⟨G7.stop _ rfl, by have := of_decide_eq_false hfew; omega⟩
    · match t, ht with
      | 0, _ => exact ⟨vec_at ((VecW.bv k0).mpr ⟨W 0 (by decide), W 1 (by decide), W 2 (by decide)⟩) k0, runs_keep o7 (c := c0) (fun _ h ↦ List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h))) k0.1 q6⟩
      | 1, _ => exact ⟨vec_at ((VecW.bv k1).mpr ⟨W 3 (by decide), W 4 (by decide), W 5 (by decide)⟩) k1, runs_keep o7 (c := c1) (fun _ h ↦ List.mem_append_right _ (List.mem_append_left _ h)) k1.1 q6'⟩
      | 2, _ => exact ⟨vec_at ((VecW.bv k2).mpr ⟨W 6 (by decide), W 7 (by decide), W 8 (by decide)⟩) k2, runs_keep o7 (c := c2) (fun _ h ↦ List.mem_append_left _ h) k2.1 q2⟩
    · have := mem_of_allOf x7 (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
      rwa [show (Sym.ptr 0 ((envO.getD i 0 + 8 : Nat) : Int)).eval (envA.envAt k (ghosts m0 vs4) st6.data) = gf m0 (envO.getD i 0) from frame_ptr H hrs4 _] at this
  refine P6.walk H hp envA_ok (bs := [(992, 16), (992, 32), (1024, 32)]) (bd := []) (fs := [(1344, .var 26), (1352, .var 27), (1360, .var 28), (672, .var 20), (680, .var 21), (688, .var 22), (696, .var 23), (704, .var 24), (712, .var 25), (1416, .var 29), (1424, .var 30), (1432, .var 31),
      (664, .var 32)]) (ms := []) ⟨rfl, rfl, (List.append_nil _).symm, by decide⟩ hrs4 (fun _ h ↦ by cases h) .nil p6 trivial
    ⟨b2.1, b2.2.1, b2.2.2, b0'.1, b0'.2.1, b0'.2.2, b1'.1, b1'.2.1, b1'.2.2, nb 0 (by decide), nb 1 (by decide), nb 2 (by decide), by show FW m0 _ _ (BitVec.ofNat 64 N).toNat; rw [nat64 hN]; exact F6.word (by decide) (by decide) wN, trivial⟩
    (fun _ h ↦ by cases h) trivial trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (c := (0, 0)) (.inl rfl) (fun w hw q hq ↦ ?_) s6
    ⟨fun st7 G7 s7 hlv ↦ leaf st7 true 7718 G7 (.inl ⟨rfl, rfl⟩) s7 (hlv rfl).1 (walk_same H P6.kept (fun _ ↦ fun h ↦ absurd rfl h) (hlv rfl).2),
      fun st7 G7 s7 hlv ↦ leaf st7 false 7685 G7 (.inr ⟨rfl, rfl⟩) s7 (hlv rfl).1 (walk_same H P6.kept (fun _ ↦ fun h ↦ absurd rfl h) (hlv rfl).2), trivial⟩
  simp only [wEnvA, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> cases hq

end

#guard_axioms env_run

end ProverAsm.Bus.X64.Products.Vert
