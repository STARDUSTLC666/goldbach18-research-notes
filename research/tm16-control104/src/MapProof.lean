import MapRules
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace QuickMap
variable (c : Case)
theorem d0_1 : ¬eq c 0 1 := by
  intro hyp
  have x0 := dir c 0 7 rfl rfl hyp
  have x1 := rev c 0 1 hyp
  have x2 := dir c 7 44 rfl rfl x1
  have x3 := refl c 3
  have x4 := dir c 10 32 rfl rfl x3
  have x5 := bv c 2 24 true x4
  have x6 := dir c 10 42 rfl rfl x3
  have x7 := bc c 24 2 34 true true x5 x6
  have x8 := copied c 32 42 rfl x3 x7
  have x9 := bv c 32 42 false x8
  have x10 := bc c 5 42 32 true false x2 x9
  have x11 := bc c 186 5 32 true true x0 x10
  have x12 := refl c 8
  have x13 := refl c 1
  have x14 := bv c 186 5 true x0
  have x15 := dir c 0 30 rfl rfl hyp
  have x16 := bc c 5 186 26 true true x14 x15
  have x17 := copied c 7 30 rfl x13 x16
  have x18 := bv c 7 30 false x17
  have x19 := dir c 0 29 rfl rfl hyp
  have x20 := bc c 5 186 27 true true x14 x19
  have x21 := copied c 7 29 rfl x13 x20
  have x22 := bc c 30 7 29 false false x18 x21
  have x23 := follow c 38 51 rfl x12 x22
  have x24 := refl c 11
  have x25 := refl c 7
  have x26 := dir c 0 39 rfl rfl hyp
  have x27 := bc c 5 186 37 true true x14 x26
  have x28 := copied c 7 39 rfl x13 x27
  have x29 := bv c 7 39 false x28
  have x30 := dir c 0 120 rfl rfl hyp
  have x31 := bc c 5 186 112 true true x14 x30
  have x32 := copied c 7 120 rfl x13 x31
  have x33 := bc c 39 7 120 false false x29 x32
  have x34 := copied c 49 130 rfl x25 x33
  have x35 := dir c 0 140 rfl rfl hyp
  have x36 := bv c 186 130 true x35
  have x37 := dir c 0 141 rfl rfl hyp
  have x38 := refl c 6
  have x39 := dir c 0 40 rfl rfl hyp
  have x40 := bc c 5 186 36 true true x14 x39
  have x41 := copied c 7 40 rfl x13 x40
  have x42 := bv c 7 40 false x41
  have x43 := dir c 0 121 rfl rfl hyp
  have x44 := bc c 5 186 111 true true x14 x43
  have x45 := copied c 7 121 rfl x13 x44
  have x46 := bc c 40 7 121 false false x42 x45
  have x47 := copied c 48 129 rfl x38 x46
  have x48 := bv c 48 129 false x47
  have x49 := bc c 186 129 48 true false x37 x48
  have x50 := bc c 130 186 48 true true x36 x49
  have x51 := bc c 49 130 48 false false x34 x50
  have x52 := follow c 53 54 rfl x24 x51
  have x53 := refl c 0
  have x54 := dir c 7 35 rfl rfl x1
  have x55 := bv c 5 33 true x54
  have x56 := bc c 33 5 42 true true x55 x2
  have x57 := follow c 35 44 rfl x53 x56
  have x58 := rev c 6 5 x57
  have x59 := chain c 11 5 6 x52 x58
  have x60 := chain c 1 11 6 x23 x59
  have x61 := chain c 0 1 6 hyp x60
  have x62 := refl c 5
  have x63 := dir c 1 2 rfl rfl x62
  have x64 := bv c 187 0 true x63
  have x65 := chain c 1 11 5 x23 x52
  have x66 := chain c 0 1 5 hyp x65
  have x67 := dir c 0 1 rfl rfl x66
  have x68 := bv c 186 187 true x67
  have x69 := bc c 187 186 36 true true x68 x39
  have x70 := bc c 0 187 36 true false x64 x69
  have x71 := output c 0 36 rfl x61 x70
  have x72 := impossible c 186 32 x11 x71
  exact x72

theorem d0_2 : ¬eq c 0 2 := by
  intro hyp
  have x0 := refl c 14
  have x1 := dir c 21 144 rfl rfl x0
  have x2 := refl c 10
  have x3 := rev c 0 2 hyp
  have x4 := refl c 2
  have x5 := dir c 33 34 rfl rfl x4
  have x6 := bv c 23 220 true x5
  have x7 := dir c 33 35 rfl rfl x3
  have x8 := bc c 220 23 33 true true x6 x7
  have x9 := copied c 34 35 rfl x3 x8
  have x10 := bv c 34 35 false x9
  have x11 := dir c 33 44 rfl rfl x3
  have x12 := bc c 220 23 42 true true x6 x11
  have x13 := copied c 34 44 rfl x3 x12
  have x14 := refl c 5
  have x15 := dir c 1 46 rfl rfl x14
  have x16 := bv c 187 44 true x15
  have x17 := dir c 1 55 rfl rfl x14
  have x18 := refl c 12
  have x19 := dir c 2 45 rfl rfl x14
  have x20 := bv c 0 41 true x19
  have x21 := dir c 2 126 rfl rfl x14
  have x22 := bc c 41 0 122 true true x20 x21
  have x23 := copied c 45 126 rfl x14 x22
  have x24 := copied c 47 128 rfl x18 x23
  have x25 := bc c 187 47 128 true false x17 x24
  have x26 := bc c 44 187 128 true true x16 x25
  have x27 := bc c 34 44 128 false false x13 x26
  have x28 := bc c 35 34 128 false false x10 x27
  have x29 := copied c 41 142 rfl x2 x28
  have x30 := bv c 41 142 false x29
  have x31 := dir c 1 2 rfl rfl x14
  have x32 := bv c 187 0 true x31
  have x33 := bv c 34 44 false x13
  have x34 := dir c 33 124 rfl rfl x4
  have x35 := bc c 220 23 310 true true x6 x34
  have x36 := copied c 34 124 rfl x4 x35
  have x37 := bc c 44 34 124 false false x33 x36
  have x38 := bc c 187 44 124 true false x15 x37
  have x39 := bc c 0 187 124 true true x32 x38
  have x40 := bc c 41 0 124 true false x20 x39
  have x41 := bc c 142 41 124 false true x30 x40
  have x42 := bc c 11 142 124 true true x1 x41
  have x43 := dir c 21 172 rfl rfl x0
  have x44 := impossible c 11 124 x42 x43
  exact x44

theorem d0_3 : ¬eq c 0 3 := by
  intro hyp
  have x0 := refl c 5
  have x1 := dir c 1 46 rfl rfl x0
  have x2 := refl c 0
  have x3 := rev c 0 3 hyp
  have x4 := dir c 32 35 rfl rfl x3
  have x5 := bv c 24 33 true x4
  have x6 := dir c 32 44 rfl rfl x3
  have x7 := bc c 33 24 42 true true x5 x6
  have x8 := copied c 35 44 rfl x2 x7
  have x9 := bv c 35 44 false x8
  have x10 := refl c 3
  have x11 := dir c 32 143 rfl rfl x10
  have x12 := bc c 33 24 127 true true x5 x11
  have x13 := copied c 35 143 rfl hyp x12
  have x14 := refl c 14
  have x15 := dir c 11 171 rfl rfl x14
  have x16 := bv c 9 143 true x15
  have x17 := bc c 35 143 9 false true x13 x16
  have x18 := bc c 44 35 9 false true x9 x17
  have x19 := bc c 187 44 9 true true x1 x18
  have x20 := follow c 35 44 rfl x2 x7
  have x21 := rev c 6 5 x20
  have x22 := follow c 35 143 rfl hyp x12
  have x23 := chain c 5 6 14 x21 x22
  have x24 := dir c 1 11 rfl rfl x23
  have x25 := impossible c 187 9 x19 x24
  exact x25

theorem d0_4 : ¬eq c 0 4 := by
  intro hyp
  have x0 := refl c 5
  have x1 := dir c 1 2 rfl rfl x0
  have x2 := dir c 2 45 rfl rfl x0
  have x3 := refl c 10
  have x4 := rev c 0 4 hyp
  have x5 := refl c 4
  have x6 := dir c 13 16 rfl rfl x5
  have x7 := bv c 7 6 true x6
  have x8 := dir c 13 35 rfl rfl x4
  have x9 := bc c 6 7 33 true true x7 x8
  have x10 := copied c 16 35 rfl x4 x9
  have x11 := bv c 16 35 false x10
  have x12 := dir c 13 44 rfl rfl x4
  have x13 := bc c 6 7 42 true true x7 x12
  have x14 := copied c 16 44 rfl x4 x13
  have x15 := dir c 1 46 rfl rfl x0
  have x16 := bv c 187 44 true x15
  have x17 := dir c 1 55 rfl rfl x0
  have x18 := refl c 12
  have x19 := bv c 0 41 true x2
  have x20 := dir c 2 126 rfl rfl x0
  have x21 := bc c 41 0 122 true true x19 x20
  have x22 := copied c 45 126 rfl x0 x21
  have x23 := copied c 47 128 rfl x18 x22
  have x24 := bc c 187 47 128 true false x17 x23
  have x25 := bc c 44 187 128 true true x16 x24
  have x26 := bc c 16 44 128 false false x14 x25
  have x27 := bc c 35 16 128 false false x11 x26
  have x28 := copied c 41 142 rfl x3 x27
  have x29 := refl c 14
  have x30 := dir c 21 144 rfl rfl x29
  have x31 := bv c 11 142 true x30
  have x32 := dir c 11 21 rfl rfl x29
  have x33 := bv c 9 11 true x32
  have x34 := bc c 142 11 9 true true x31 x33
  have x35 := bc c 41 142 9 false false x28 x34
  have x36 := bc c 0 41 9 true false x2 x35
  have x37 := bc c 187 0 9 true true x1 x36
  have x38 := follow c 16 44 rfl x4 x13
  have x39 := rev c 9 5 x38
  have x40 := refl c 9
  have x41 := dir c 11 170 rfl rfl x29
  have x42 := dir c 21 23 rfl rfl x29
  have x43 := bv c 11 209 true x42
  have x44 := bc c 209 11 142 true true x43 x30
  have x45 := copied c 23 144 rfl x29 x44
  have x46 := bv c 23 144 false x45
  have x47 := dir c 21 159 rfl rfl x29
  have x48 := bc c 209 11 157 true true x43 x47
  have x49 := copied c 23 159 rfl x29 x48
  have x50 := bc c 144 23 159 false false x46 x49
  have x51 := bc c 9 144 159 true false x41 x50
  have x52 := bc c 11 9 159 true true x33 x51
  have x53 := bc c 142 11 159 true false x31 x52
  have x54 := bc c 41 142 159 false true x28 x53
  have x55 := bc c 0 41 159 true true x2 x54
  have x56 := bc c 187 0 159 true false x1 x55
  have x57 := bc c 44 187 159 true true x16 x56
  have x58 := bc c 16 44 159 false false x14 x57
  have x59 := follow c 18 165 rfl x40 x58
  have x60 := chain c 5 9 14 x39 x59
  have x61 := dir c 1 11 rfl rfl x60
  have x62 := impossible c 187 9 x37 x61
  exact x62

theorem d0_5 : ¬eq c 0 5 := by
  intro hyp
  have x0 := refl c 12
  have x1 := refl c 5
  have x2 := dir c 0 1 rfl rfl hyp
  have x3 := bv c 186 187 true x2
  have x4 := dir c 0 45 rfl rfl hyp
  have x5 := bc c 187 186 41 true true x3 x4
  have x6 := copied c 1 45 rfl x1 x5
  have x7 := copied c 3 47 rfl x0 x6
  have x8 := dir c 1 55 rfl rfl x1
  have x9 := bv c 187 47 true x8
  have x10 := dir c 1 2 rfl rfl x1
  have x11 := rev c 0 5 hyp
  have x12 := bv c 187 0 true x10
  have x13 := dir c 1 44 rfl rfl x11
  have x14 := bc c 0 187 42 true true x12 x13
  have x15 := follow c 2 44 rfl x11 x14
  have x16 := rev c 12 5 x15
  have x17 := dir c 1 35 rfl rfl x11
  have x18 := bc c 0 187 33 true true x12 x17
  have x19 := follow c 2 35 rfl x11 x18
  have x20 := chain c 5 12 6 x16 x19
  have x21 := chain c 0 5 6 hyp x20
  have x22 := refl c 2
  have x23 := refl c 14
  have x24 := dir c 21 23 rfl rfl x23
  have x25 := bv c 11 209 true x24
  have x26 := dir c 11 21 rfl rfl x23
  have x27 := bv c 9 11 true x26
  have x28 := refl c 10
  have x29 := dir c 0 126 rfl rfl hyp
  have x30 := bc c 187 186 122 true true x3 x29
  have x31 := copied c 1 126 rfl x1 x30
  have x32 := copied c 3 128 rfl x0 x31
  have x33 := copied c 9 142 rfl x28 x32
  have x34 := bc c 11 9 142 true false x27 x33
  have x35 := bc c 209 11 142 true true x25 x34
  have x36 := copied c 23 144 rfl x23 x35
  have x37 := copied c 11 144 rfl x23 x33
  have x38 := bv c 11 144 false x37
  have x39 := dir c 1 46 rfl rfl x1
  have x40 := copied c 2 44 rfl x11 x14
  have x41 := bv c 2 44 false x40
  have x42 := copied c 2 35 rfl x11 x18
  have x43 := bc c 44 2 35 false false x41 x42
  have x44 := bc c 187 44 35 true false x39 x43
  have x45 := bc c 47 187 35 true true x9 x44
  have x46 := bc c 3 47 35 false false x7 x45
  have x47 := copied c 9 41 rfl x28 x46
  have x48 := bv c 186 41 true x4
  have x49 := bc c 0 187 47 true true x12 x8
  have x50 := copied c 2 55 rfl x1 x49
  have x51 := bc c 44 2 55 false false x41 x50
  have x52 := bc c 187 44 55 true false x39 x51
  have x53 := bc c 186 187 55 true true x2 x52
  have x54 := bc c 41 186 55 true false x48 x53
  have x55 := bc c 9 41 55 false true x47 x54
  have x56 := bc c 11 9 55 true true x27 x55
  have x57 := bc c 144 11 55 false false x38 x56
  have x58 := bc c 23 144 55 false false x36 x57
  have x59 := copied c 33 57 rfl x22 x58
  have x60 := bc c 187 33 57 true false x17 x59
  have x61 := bc c 186 187 57 true true x2 x60
  have x62 := copied c 0 61 rfl x21 x61
  have x63 := bc c 187 0 61 true false x10 x62
  have x64 := bc c 47 187 61 true true x9 x63
  have x65 := bc c 3 47 61 false false x7 x64
  have x66 := dir c 1 75 rfl rfl x20
  have x67 := bc c 186 187 71 true true x2 x66
  have x68 := bc c 41 186 71 true false x48 x67
  have x69 := bc c 9 41 71 false true x47 x68
  have x70 := output c 9 71 rfl x28 x69
  have x71 := impossible c 3 61 x65 x70
  exact x71

theorem d0_6 : ¬eq c 0 6 := by
  intro hyp
  have x0 := refl c 5
  have x1 := dir c 1 2 rfl rfl x0
  have x2 := dir c 2 126 rfl rfl x0
  have x3 := refl c 10
  have x4 := refl c 12
  have x5 := dir c 3 56 rfl rfl x4
  have x6 := dir c 47 56 rfl rfl x4
  have x7 := bv c 45 54 true x6
  have x8 := bc c 1 54 45 true true x5 x7
  have x9 := copied c 3 47 rfl x4 x8
  have x10 := dir c 1 55 rfl rfl x0
  have x11 := bv c 187 47 true x10
  have x12 := dir c 1 92 rfl rfl x0
  have x13 := refl c 0
  have x14 := refl c 2
  have x15 := bv c 187 0 true x1
  have x16 := bc c 0 187 47 true true x15 x10
  have x17 := copied c 2 55 rfl x0 x16
  have x18 := bv c 2 55 false x17
  have x19 := dir c 1 46 rfl rfl x0
  have x20 := bc c 0 187 44 true true x15 x19
  have x21 := copied c 2 46 rfl x0 x20
  have x22 := bc c 55 2 46 false false x18 x21
  have x23 := copied c 57 58 rfl x14 x22
  have x24 := bv c 57 58 false x23
  have x25 := dir c 1 80 rfl rfl x0
  have x26 := bc c 0 187 74 true true x15 x25
  have x27 := copied c 2 80 rfl x0 x26
  have x28 := bc c 55 2 80 false false x18 x27
  have x29 := copied c 57 82 rfl x14 x28
  have x30 := bc c 58 57 82 false false x24 x29
  have x31 := copied c 60 84 rfl x13 x30
  have x32 := bv c 60 84 false x31
  have x33 := dir c 1 106 rfl rfl x0
  have x34 := bc c 0 187 96 true true x15 x33
  have x35 := copied c 2 106 rfl x0 x34
  have x36 := bc c 55 2 106 false false x18 x35
  have x37 := copied c 57 108 rfl x14 x36
  have x38 := bc c 58 57 108 false false x24 x37
  have x39 := copied c 60 110 rfl x13 x38
  have x40 := bc c 84 60 110 false false x32 x39
  have x41 := bc c 187 84 110 true false x12 x40
  have x42 := bc c 47 187 110 true true x11 x41
  have x43 := bc c 3 47 110 false false x9 x42
  have x44 := copied c 9 122 rfl x3 x43
  have x45 := bv c 9 122 false x44
  have x46 := dir c 25 56 rfl rfl x4
  have x47 := bv c 21 54 true x46
  have x48 := bc c 1 54 21 true true x5 x47
  have x49 := copied c 3 25 rfl x4 x48
  have x50 := copied c 9 31 rfl x3 x49
  have x51 := bc c 122 9 31 false false x45 x50
  have x52 := bc c 0 122 31 true false x2 x51
  have x53 := bc c 187 0 31 true true x1 x52
  have x54 := rev c 0 6 hyp
  have x55 := refl c 3
  have x56 := dir c 10 32 rfl rfl x55
  have x57 := bv c 2 24 true x56
  have x58 := dir c 10 42 rfl rfl x55
  have x59 := bc c 24 2 34 true true x57 x58
  have x60 := copied c 32 42 rfl x55 x59
  have x61 := follow c 36 44 rfl x54 x60
  have x62 := rev c 7 5 x61
  have x63 := dir c 1 37 rfl rfl x62
  have x64 := impossible c 187 31 x53 x63
  exact x64

theorem d0_8 : ¬eq c 0 8 := by
  intro hyp
  have x0 := refl c 8
  have x1 := dir c 0 6 rfl rfl hyp
  have x2 := bv c 186 192 true x1
  have x3 := dir c 0 28 rfl rfl hyp
  have x4 := bc c 192 186 18 true true x2 x3
  have x5 := copied c 6 28 rfl x0 x4
  have x6 := dir c 0 66 rfl rfl hyp
  have x7 := bv c 186 28 true x6
  have x8 := dir c 0 101 rfl rfl hyp
  have x9 := refl c 1
  have x10 := refl c 7
  have x11 := dir c 0 38 rfl rfl hyp
  have x12 := bc c 192 186 30 true true x2 x11
  have x13 := copied c 6 38 rfl x0 x12
  have x14 := bv c 6 38 false x13
  have x15 := dir c 0 51 rfl rfl hyp
  have x16 := bc c 192 186 29 true true x2 x15
  have x17 := copied c 6 51 rfl x0 x16
  have x18 := bc c 38 6 51 false false x14 x17
  have x19 := copied c 50 65 rfl x10 x18
  have x20 := bv c 50 65 false x19
  have x21 := dir c 0 116 rfl rfl hyp
  have x22 := bc c 192 186 66 true true x2 x21
  have x23 := copied c 6 116 rfl x0 x22
  have x24 := bc c 38 6 116 false false x14 x23
  have x25 := copied c 50 134 rfl x10 x24
  have x26 := bc c 65 50 134 false false x20 x25
  have x27 := copied c 67 136 rfl x9 x26
  have x28 := bc c 186 67 136 true false x8 x27
  have x29 := bc c 28 186 136 true true x7 x28
  have x30 := bc c 6 28 136 false false x5 x29
  have x31 := refl c 4
  have x32 := dir c 16 158 rfl rfl x31
  have x33 := impossible c 6 136 x30 x32
  exact x33

theorem d0_9 : ¬eq c 0 9 := by
  intro hyp
  have x0 := refl c 4
  have x1 := dir c 13 16 rfl rfl x0
  have x2 := bv c 7 6 true x1
  have x3 := refl c 15
  have x4 := dir c 0 19 rfl rfl hyp
  have x5 := bv c 186 15 true x4
  have x6 := dir c 0 165 rfl rfl hyp
  have x7 := refl c 14
  have x8 := dir c 21 23 rfl rfl x7
  have x9 := bv c 11 209 true x8
  have x10 := dir c 21 159 rfl rfl x7
  have x11 := bc c 209 11 157 true true x9 x10
  have x12 := copied c 23 159 rfl x7 x11
  have x13 := bv c 23 159 false x12
  have x14 := dir c 21 144 rfl rfl x7
  have x15 := bc c 209 11 142 true true x9 x14
  have x16 := copied c 23 144 rfl x7 x15
  have x17 := dir c 11 170 rfl rfl x7
  have x18 := bv c 9 144 true x17
  have x19 := dir c 11 21 rfl rfl x7
  have x20 := dir c 21 150 rfl rfl x7
  have x21 := bc c 9 11 148 true true x19 x20
  have x22 := bc c 144 9 148 true false x18 x21
  have x23 := bc c 23 144 148 false true x16 x22
  have x24 := bc c 159 23 148 false true x13 x23
  have x25 := bc c 186 159 148 true true x6 x24
  have x26 := bc c 15 186 148 true false x5 x25
  have x27 := output c 15 148 rfl x3 x26
  have x28 := output c 13 146 rfl x0 x27
  have x29 := bc c 6 7 140 true true x2 x28
  have x30 := dir c 16 146 rfl rfl x0
  have x31 := impossible c 6 140 x29 x30
  exact x31

theorem d0_10 : ¬eq c 0 10 := by
  intro hyp
  have x0 := refl c 5
  have x1 := dir c 1 46 rfl rfl x0
  have x2 := refl c 0
  have x3 := rev c 0 10 hyp
  have x4 := dir c 9 35 rfl rfl x3
  have x5 := bv c 3 33 true x4
  have x6 := dir c 9 44 rfl rfl x3
  have x7 := bc c 33 3 42 true true x5 x6
  have x8 := copied c 35 44 rfl x2 x7
  have x9 := bv c 35 44 false x8
  have x10 := dir c 0 41 rfl rfl hyp
  have x11 := bv c 186 35 true x10
  have x12 := dir c 0 9 rfl rfl hyp
  have x13 := refl c 3
  have x14 := dir c 10 32 rfl rfl x13
  have x15 := bv c 2 24 true x14
  have x16 := dir c 10 42 rfl rfl x13
  have x17 := bc c 24 2 34 true true x15 x16
  have x18 := copied c 32 42 rfl x13 x17
  have x19 := bv c 32 42 false x18
  have x20 := bc c 3 42 32 true false x6 x19
  have x21 := bc c 186 3 32 true true x12 x20
  have x22 := bc c 35 186 32 true false x11 x21
  have x23 := bc c 44 35 32 false true x9 x22
  have x24 := bc c 187 44 32 true true x1 x23
  have x25 := follow c 35 44 rfl x2 x7
  have x26 := rev c 6 5 x25
  have x27 := dir c 1 36 rfl rfl x26
  have x28 := impossible c 187 32 x24 x27
  exact x28

theorem d0_11 : ¬eq c 0 11 := by
  intro hyp
  have x0 := refl c 11
  have x1 := dir c 0 52 rfl rfl hyp
  have x2 := bv c 186 50 true x1
  have x3 := dir c 0 54 rfl rfl hyp
  have x4 := bc c 50 186 48 true true x2 x3
  have x5 := follow c 52 54 rfl x0 x4
  have x6 := chain c 0 11 5 hyp x5
  have x7 := clash c 0 5 (d0_5 c) x6
  exact x7

theorem d0_12 : ¬eq c 0 12 := by
  intro hyp
  have x0 := dir c 0 56 rfl rfl hyp
  have x1 := refl c 12
  have x2 := dir c 3 56 rfl rfl x1
  have x3 := bv c 1 54 true x2
  have x4 := bc c 186 54 1 true true x0 x3
  have x5 := copied c 0 3 rfl hyp x4
  have x6 := bv c 0 3 false x5
  have x7 := refl c 5
  have x8 := dir c 2 126 rfl rfl x7
  have x9 := refl c 10
  have x10 := refl c 0
  have x11 := rev c 0 12 hyp
  have x12 := dir c 56 60 rfl rfl x11
  have x13 := bv c 54 58 true x12
  have x14 := dir c 56 110 rfl rfl x11
  have x15 := bc c 58 54 108 true true x13 x14
  have x16 := copied c 60 110 rfl x10 x15
  have x17 := bv c 60 110 false x16
  have x18 := dir c 56 128 rfl rfl x1
  have x19 := bc c 58 54 126 true true x13 x18
  have x20 := copied c 60 128 rfl hyp x19
  have x21 := bc c 110 60 128 false false x17 x20
  have x22 := copied c 122 142 rfl x9 x21
  have x23 := refl c 14
  have x24 := dir c 21 144 rfl rfl x23
  have x25 := bv c 11 142 true x24
  have x26 := dir c 11 21 rfl rfl x23
  have x27 := bv c 9 11 true x26
  have x28 := dir c 11 170 rfl rfl x23
  have x29 := dir c 21 23 rfl rfl x23
  have x30 := bv c 11 209 true x29
  have x31 := bc c 209 11 142 true true x30 x24
  have x32 := copied c 23 144 rfl x23 x31
  have x33 := bv c 23 144 false x32
  have x34 := refl c 2
  have x35 := dir c 33 59 rfl rfl x34
  have x36 := dir c 33 34 rfl rfl x34
  have x37 := bv c 23 220 true x36
  have x38 := dir c 33 43 rfl rfl x34
  have x39 := bc c 220 23 229 true true x37 x38
  have x40 := copied c 34 43 rfl x34 x39
  have x41 := bv c 34 43 false x40
  have x42 := refl c 3
  have x43 := dir c 10 42 rfl rfl x42
  have x44 := bv c 2 34 true x43
  have x45 := dir c 56 125 rfl rfl x11
  have x46 := bc c 58 54 123 true true x13 x45
  have x47 := follow c 60 125 rfl x10 x46
  have x48 := rev c 6 5 x47
  have x49 := dir c 1 2 rfl rfl x7
  have x50 := bv c 187 0 true x49
  have x51 := dir c 1 36 rfl rfl x48
  have x52 := dir c 10 32 rfl rfl x42
  have x53 := bv c 2 24 true x52
  have x54 := bc c 24 2 34 true true x53 x43
  have x55 := copied c 32 42 rfl x42 x54
  have x56 := dir c 44 56 rfl rfl hyp
  have x57 := dir c 1 55 rfl rfl x7
  have x58 := bc c 0 187 47 true true x50 x57
  have x59 := copied c 2 55 rfl x7 x58
  have x60 := bv c 2 55 false x59
  have x61 := dir c 1 46 rfl rfl x7
  have x62 := bc c 0 187 44 true true x50 x61
  have x63 := copied c 2 46 rfl x7 x62
  have x64 := bc c 55 2 46 false false x60 x63
  have x65 := copied c 57 58 rfl x34 x64
  have x66 := bv c 57 58 false x65
  have x67 := bc c 54 58 57 true false x12 x66
  have x68 := bc c 42 54 57 true true x56 x67
  have x69 := bc c 32 42 57 false false x55 x68
  have x70 := bc c 187 32 57 true false x51 x69
  have x71 := bc c 0 187 57 true true x50 x70
  have x72 := copied c 2 61 rfl x48 x71
  have x73 := bc c 34 2 61 true false x44 x72
  have x74 := bc c 43 34 61 false true x41 x73
  have x75 := bc c 23 43 61 true true x35 x74
  have x76 := bc c 144 23 61 false false x33 x75
  have x77 := bc c 9 144 61 true false x28 x76
  have x78 := bc c 11 9 61 true true x27 x77
  have x79 := bc c 142 11 61 true false x25 x78
  have x80 := bc c 122 142 61 false true x22 x79
  have x81 := bc c 0 122 61 true true x8 x80
  have x82 := bc c 3 0 61 false false x6 x81
  have x83 := bv c 122 142 false x22
  have x84 := bv c 0 122 true x8
  have x85 := dir c 1 75 rfl rfl x48
  have x86 := bc c 0 187 71 true true x50 x85
  have x87 := bc c 122 0 71 true false x84 x86
  have x88 := bc c 142 122 71 false true x83 x87
  have x89 := bc c 11 142 71 true true x24 x88
  have x90 := bc c 9 11 71 true false x26 x89
  have x91 := output c 9 71 rfl x9 x90
  have x92 := impossible c 3 61 x82 x91
  exact x92

theorem d0_13 : ¬eq c 0 13 := by
  intro hyp
  have x0 := refl c 13
  have x1 := dir c 0 72 rfl rfl hyp
  have x2 := bv c 186 60 true x1
  have x3 := dir c 0 185 rfl rfl hyp
  have x4 := bc c 60 186 177 true true x2 x3
  have x5 := follow c 72 185 rfl x0 x4
  have x6 := rev c 2 13 x5
  have x7 := chain c 0 13 2 hyp x6
  have x8 := clash c 0 2 (d0_2 c) x7
  exact x8

theorem d0_14 : ¬eq c 0 14 := by
  intro hyp
  have x0 := refl c 5
  have x1 := dir c 1 46 rfl rfl x0
  have x2 := rev c 0 14 hyp
  have x3 := refl c 14
  have x4 := dir c 21 23 rfl rfl x3
  have x5 := bv c 11 209 true x4
  have x6 := dir c 21 44 rfl rfl x2
  have x7 := bc c 209 11 42 true true x5 x6
  have x8 := copied c 23 44 rfl x2 x7
  have x9 := bv c 23 44 false x8
  have x10 := dir c 21 144 rfl rfl x3
  have x11 := bc c 209 11 142 true true x5 x10
  have x12 := copied c 23 144 rfl x3 x11
  have x13 := dir c 0 170 rfl rfl hyp
  have x14 := bv c 186 144 true x13
  have x15 := dir c 0 21 rfl rfl hyp
  have x16 := refl c 3
  have x17 := dir c 10 32 rfl rfl x16
  have x18 := bv c 2 24 true x17
  have x19 := dir c 10 42 rfl rfl x16
  have x20 := bc c 24 2 34 true true x18 x19
  have x21 := copied c 32 42 rfl x16 x20
  have x22 := bv c 32 42 false x21
  have x23 := bc c 11 42 32 true false x6 x22
  have x24 := bc c 186 11 32 true true x15 x23
  have x25 := bc c 144 186 32 true false x14 x24
  have x26 := bc c 23 144 32 false true x12 x25
  have x27 := bc c 44 23 32 false true x9 x26
  have x28 := bc c 187 44 32 true true x1 x27
  have x29 := follow c 23 44 rfl x2 x7
  have x30 := rev c 15 5 x29
  have x31 := dir c 21 35 rfl rfl x2
  have x32 := bc c 209 11 33 true true x5 x31
  have x33 := follow c 23 35 rfl x2 x32
  have x34 := chain c 5 15 6 x30 x33
  have x35 := dir c 1 36 rfl rfl x34
  have x36 := impossible c 187 32 x28 x35
  exact x36

theorem d0_15 : ¬eq c 0 15 := by
  intro hyp
  have x0 := refl c 5
  have x1 := dir c 1 2 rfl rfl x0
  have x2 := dir c 2 126 rfl rfl x0
  have x3 := refl c 10
  have x4 := refl c 12
  have x5 := dir c 3 56 rfl rfl x4
  have x6 := dir c 47 56 rfl rfl x4
  have x7 := bv c 45 54 true x6
  have x8 := bc c 1 54 45 true true x5 x7
  have x9 := copied c 3 47 rfl x4 x8
  have x10 := dir c 1 55 rfl rfl x0
  have x11 := bv c 187 47 true x10
  have x12 := dir c 1 92 rfl rfl x0
  have x13 := refl c 0
  have x14 := refl c 2
  have x15 := bv c 187 0 true x1
  have x16 := bc c 0 187 47 true true x15 x10
  have x17 := copied c 2 55 rfl x0 x16
  have x18 := bv c 2 55 false x17
  have x19 := dir c 1 46 rfl rfl x0
  have x20 := bc c 0 187 44 true true x15 x19
  have x21 := copied c 2 46 rfl x0 x20
  have x22 := bc c 55 2 46 false false x18 x21
  have x23 := copied c 57 58 rfl x14 x22
  have x24 := bv c 57 58 false x23
  have x25 := dir c 1 80 rfl rfl x0
  have x26 := bc c 0 187 74 true true x15 x25
  have x27 := copied c 2 80 rfl x0 x26
  have x28 := bc c 55 2 80 false false x18 x27
  have x29 := copied c 57 82 rfl x14 x28
  have x30 := bc c 58 57 82 false false x24 x29
  have x31 := copied c 60 84 rfl x13 x30
  have x32 := bv c 60 84 false x31
  have x33 := dir c 1 106 rfl rfl x0
  have x34 := bc c 0 187 96 true true x15 x33
  have x35 := copied c 2 106 rfl x0 x34
  have x36 := bc c 55 2 106 false false x18 x35
  have x37 := copied c 57 108 rfl x14 x36
  have x38 := bc c 58 57 108 false false x24 x37
  have x39 := copied c 60 110 rfl x13 x38
  have x40 := bc c 84 60 110 false false x32 x39
  have x41 := bc c 187 84 110 true false x12 x40
  have x42 := bc c 47 187 110 true true x11 x41
  have x43 := bc c 3 47 110 false false x9 x42
  have x44 := copied c 9 122 rfl x3 x43
  have x45 := bv c 9 122 false x44
  have x46 := dir c 25 56 rfl rfl x4
  have x47 := bv c 21 54 true x46
  have x48 := bc c 1 54 21 true true x5 x47
  have x49 := copied c 3 25 rfl x4 x48
  have x50 := copied c 9 31 rfl x3 x49
  have x51 := bc c 122 9 31 false false x45 x50
  have x52 := bc c 0 122 31 true false x2 x51
  have x53 := bc c 187 0 31 true true x1 x52
  have x54 := dir c 33 59 rfl rfl x14
  have x55 := dir c 33 34 rfl rfl x14
  have x56 := bv c 23 220 true x55
  have x57 := dir c 33 43 rfl rfl x14
  have x58 := bc c 220 23 229 true true x56 x57
  have x59 := copied c 34 43 rfl x14 x58
  have x60 := bv c 34 43 false x59
  have x61 := refl c 3
  have x62 := dir c 10 42 rfl rfl x61
  have x63 := bv c 2 34 true x62
  have x64 := bc c 34 2 55 true false x63 x17
  have x65 := bc c 43 34 55 false true x60 x64
  have x66 := bc c 23 43 55 true true x54 x65
  have x67 := copied c 33 57 rfl x14 x66
  have x68 := rev c 0 15 hyp
  have x69 := refl c 14
  have x70 := dir c 14 21 rfl rfl x69
  have x71 := dir c 11 21 rfl rfl x69
  have x72 := bv c 9 11 true x71
  have x73 := bv c 0 122 true x2
  have x74 := bc c 187 84 60 true false x12 x32
  have x75 := bc c 0 187 60 true true x15 x74
  have x76 := bc c 122 0 60 true false x73 x75
  have x77 := bc c 9 122 60 false true x44 x76
  have x78 := bc c 11 9 60 true true x72 x77
  have x79 := bc c 12 11 60 true false x70 x78
  have x80 := output c 12 60 rfl x68 x79
  have x81 := bv c 8 58 true x80
  have x82 := bc c 122 0 44 true false x73 x20
  have x83 := bc c 9 122 44 false true x44 x82
  have x84 := bc c 11 9 44 true true x72 x83
  have x85 := bc c 12 11 44 true false x70 x84
  have x86 := output c 12 44 rfl x68 x85
  have x87 := bc c 58 8 42 true true x81 x86
  have x88 := bc c 57 58 42 false false x23 x87
  have x89 := bc c 33 57 42 false false x67 x88
  have x90 := follow c 35 44 rfl x13 x89
  have x91 := rev c 6 5 x90
  have x92 := refl c 6
  have x93 := dir c 10 32 rfl rfl x61
  have x94 := bv c 2 24 true x93
  have x95 := bc c 24 2 34 true true x94 x62
  have x96 := copied c 32 42 rfl x61 x95
  have x97 := bv c 8 42 true x86
  have x98 := bc c 8 58 57 true false x80 x24
  have x99 := bc c 42 8 57 true true x97 x98
  have x100 := bc c 32 42 57 false false x96 x99
  have x101 := follow c 36 61 rfl x92 x100
  have x102 := rev c 7 6 x101
  have x103 := chain c 5 6 7 x91 x102
  have x104 := dir c 1 37 rfl rfl x103
  have x105 := impossible c 187 31 x53 x104
  exact x105

theorem d1_2 : ¬eq c 1 2 := by
  intro hyp
  have x0 := refl c 5
  have x1 := dir c 1 2 rfl rfl x0
  have x2 := bv c 187 0 true x1
  have x3 := dir c 1 55 rfl rfl x0
  have x4 := refl c 12
  have x5 := dir c 3 56 rfl rfl x4
  have x6 := dir c 47 56 rfl rfl x4
  have x7 := bv c 45 54 true x6
  have x8 := bc c 1 54 45 true true x5 x7
  have x9 := copied c 3 47 rfl x4 x8
  have x10 := bv c 3 47 false x9
  have x11 := refl c 1
  have x12 := rev c 1 2 hyp
  have x13 := dir c 34 39 rfl rfl x12
  have x14 := bv c 220 37 true x13
  have x15 := dir c 34 40 rfl rfl x12
  have x16 := bc c 37 220 36 true true x14 x15
  have x17 := follow c 39 40 rfl x11 x16
  have x18 := rev c 1 10 x17
  have x19 := chain c 10 1 2 x18 hyp
  have x20 := dir c 9 34 rfl rfl x19
  have x21 := dir c 34 140 rfl rfl x12
  have x22 := refl c 7
  have x23 := dir c 34 120 rfl rfl x12
  have x24 := bc c 37 220 112 true true x14 x23
  have x25 := copied c 39 120 rfl x11 x24
  have x26 := copied c 49 130 rfl x22 x25
  have x27 := bv c 49 130 false x26
  have x28 := bc c 220 130 49 true false x21 x27
  have x29 := bc c 3 220 49 true true x20 x28
  have x30 := bc c 47 3 49 false false x10 x29
  have x31 := bc c 187 47 49 true false x3 x30
  have x32 := bc c 0 187 49 true true x2 x31
  have x33 := refl c 11
  have x34 := bv c 220 130 true x21
  have x35 := dir c 34 141 rfl rfl x12
  have x36 := refl c 6
  have x37 := copied c 39 40 rfl x11 x16
  have x38 := bv c 39 40 false x37
  have x39 := dir c 34 70 rfl rfl x12
  have x40 := bv c 1 54 true x5
  have x41 := dir c 3 107 rfl rfl x4
  have x42 := bc c 54 1 105 true true x40 x41
  have x43 := copied c 56 107 rfl x4 x42
  have x44 := copied c 62 111 rfl x36 x43
  have x45 := bc c 220 62 111 true false x39 x44
  have x46 := bc c 37 220 111 true true x14 x45
  have x47 := copied c 39 121 rfl x11 x46
  have x48 := bc c 40 39 121 false false x38 x47
  have x49 := copied c 48 129 rfl x36 x48
  have x50 := bv c 48 129 false x49
  have x51 := bc c 220 129 48 true false x35 x50
  have x52 := bc c 130 220 48 true true x34 x51
  have x53 := bc c 49 130 48 false false x26 x52
  have x54 := follow c 53 54 rfl x33 x53
  have x55 := rev c 11 5 x54
  have x56 := dir c 2 53 rfl rfl x55
  have x57 := impossible c 0 49 x32 x56
  exact x57

theorem d1_3 : ¬eq c 1 3 := by
  intro hyp
  have x0 := dir c 7 10 rfl rfl hyp
  have x1 := bv c 5 2 true x0
  have x2 := separate c 7 32 rfl hyp (d1_2 c)
  have x3 := bc c 2 5 24 true true x1 x2
  have x4 := refl c 3
  have x5 := dir c 10 32 rfl rfl x4
  have x6 := impossible c 2 24 x3 x5
  exact x6

theorem d1_4 : ¬eq c 1 4 := by
  intro hyp
  have x0 := refl c 1
  have x1 := rev c 1 4 hyp
  have x2 := dir c 16 29 rfl rfl x1
  have x3 := bv c 6 27 true x2
  have x4 := dir c 16 30 rfl rfl x1
  have x5 := bc c 27 6 26 true true x3 x4
  have x6 := follow c 29 30 rfl x0 x5
  have x7 := separate c 7 9 rfl x6 (d1_3 c)
  have x8 := bv c 5 3 true x7
  have x9 := refl c 4
  have x10 := dir c 16 146 rfl rfl x9
  have x11 := bc c 27 6 140 true true x3 x10
  have x12 := follow c 29 146 rfl hyp x11
  have x13 := dir c 7 11 rfl rfl x12
  have x14 := bc c 3 5 9 true true x8 x13
  have x15 := rev c 1 10 x6
  have x16 := chain c 10 1 14 x15 x12
  have x17 := dir c 9 11 rfl rfl x16
  have x18 := impossible c 3 9 x14 x17
  exact x18

theorem d1_5 : ¬eq c 1 5 := by
  intro hyp
  have x0 := refl c 5
  have x1 := dir c 1 2 rfl rfl x0
  have x2 := rev c 1 5 hyp
  have x3 := dir c 2 140 rfl rfl x2
  have x4 := refl c 7
  have x5 := refl c 1
  have x6 := dir c 2 7 rfl rfl x2
  have x7 := bv c 0 5 true x6
  have x8 := dir c 2 39 rfl rfl x2
  have x9 := bc c 5 0 37 true true x7 x8
  have x10 := copied c 7 39 rfl x5 x9
  have x11 := bv c 7 39 false x10
  have x12 := dir c 2 120 rfl rfl x2
  have x13 := bc c 5 0 112 true true x7 x12
  have x14 := copied c 7 120 rfl x5 x13
  have x15 := bc c 39 7 120 false false x11 x14
  have x16 := copied c 49 130 rfl x4 x15
  have x17 := bv c 49 130 false x16
  have x18 := bc c 0 130 49 true false x3 x17
  have x19 := bc c 187 0 49 true true x1 x18
  have x20 := refl c 8
  have x21 := dir c 2 30 rfl rfl x2
  have x22 := bc c 5 0 26 true true x7 x21
  have x23 := copied c 7 30 rfl x5 x22
  have x24 := bv c 7 30 false x23
  have x25 := dir c 2 29 rfl rfl x2
  have x26 := bc c 5 0 27 true true x7 x25
  have x27 := copied c 7 29 rfl x5 x26
  have x28 := bc c 30 7 29 false false x24 x27
  have x29 := follow c 38 51 rfl x20 x28
  have x30 := chain c 5 1 11 x2 x29
  have x31 := refl c 12
  have x32 := dir c 3 56 rfl rfl x31
  have x33 := refl c 11
  have x34 := bv c 0 130 true x3
  have x35 := dir c 2 141 rfl rfl x2
  have x36 := refl c 6
  have x37 := dir c 2 40 rfl rfl x2
  have x38 := bc c 5 0 36 true true x7 x37
  have x39 := copied c 7 40 rfl x5 x38
  have x40 := bv c 7 40 false x39
  have x41 := dir c 2 121 rfl rfl x2
  have x42 := bc c 5 0 111 true true x7 x41
  have x43 := copied c 7 121 rfl x5 x42
  have x44 := bc c 40 7 121 false false x40 x43
  have x45 := copied c 48 129 rfl x36 x44
  have x46 := bv c 48 129 false x45
  have x47 := bc c 0 129 48 true false x35 x46
  have x48 := bc c 130 0 48 true true x34 x47
  have x49 := bc c 49 130 48 false false x16 x48
  have x50 := copied c 53 54 rfl x33 x49
  have x51 := bv c 53 54 false x50
  have x52 := bc c 1 54 53 true false x32 x51
  have x53 := output c 1 53 rfl x30 x52
  have x54 := impossible c 187 49 x19 x53
  exact x54

theorem d1_6 : ¬eq c 1 6 := by
  intro hyp
  have x0 := refl c 8
  have x1 := refl c 1
  have x2 := rev c 1 6 hyp
  have x3 := dir c 4 7 rfl rfl x2
  have x4 := bv c 190 5 true x3
  have x5 := dir c 4 30 rfl rfl x2
  have x6 := bc c 5 190 26 true true x4 x5
  have x7 := copied c 7 30 rfl x1 x6
  have x8 := bv c 7 30 false x7
  have x9 := dir c 4 29 rfl rfl x2
  have x10 := bc c 5 190 27 true true x4 x9
  have x11 := copied c 7 29 rfl x1 x10
  have x12 := bc c 30 7 29 false false x8 x11
  have x13 := follow c 38 51 rfl x0 x12
  have x14 := refl c 11
  have x15 := refl c 7
  have x16 := dir c 4 39 rfl rfl x2
  have x17 := bc c 5 190 37 true true x4 x16
  have x18 := copied c 7 39 rfl x1 x17
  have x19 := bv c 7 39 false x18
  have x20 := dir c 4 120 rfl rfl x2
  have x21 := bc c 5 190 112 true true x4 x20
  have x22 := copied c 7 120 rfl x1 x21
  have x23 := bc c 39 7 120 false false x19 x22
  have x24 := copied c 49 130 rfl x15 x23
  have x25 := dir c 4 140 rfl rfl x2
  have x26 := bv c 190 130 true x25
  have x27 := refl c 6
  have x28 := dir c 7 26 rfl rfl hyp
  have x29 := bv c 5 20 true x28
  have x30 := dir c 7 48 rfl rfl hyp
  have x31 := bc c 20 5 40 true true x29 x30
  have x32 := copied c 26 48 rfl x27 x31
  have x33 := bc c 190 26 48 true false x5 x32
  have x34 := bc c 130 190 48 true true x26 x33
  have x35 := bc c 49 130 48 false false x24 x34
  have x36 := follow c 53 54 rfl x14 x35
  have x37 := chain c 1 11 5 x13 x36
  have x38 := clash c 1 5 (d1_5 c) x37
  exact x38

theorem d1_7 : ¬eq c 1 7 := by
  intro hyp
  have x0 := refl c 8
  have x1 := refl c 1
  have x2 := rev c 1 7 hyp
  have x3 := dir c 5 7 rfl rfl x2
  have x4 := bv c 191 5 true x3
  have x5 := dir c 5 30 rfl rfl x2
  have x6 := bc c 5 191 26 true true x4 x5
  have x7 := copied c 7 30 rfl x1 x6
  have x8 := bv c 7 30 false x7
  have x9 := dir c 5 29 rfl rfl x2
  have x10 := bc c 5 191 27 true true x4 x9
  have x11 := copied c 7 29 rfl x1 x10
  have x12 := bc c 30 7 29 false false x8 x11
  have x13 := follow c 38 51 rfl x0 x12
  have x14 := refl c 11
  have x15 := refl c 7
  have x16 := dir c 7 27 rfl rfl hyp
  have x17 := bv c 5 19 true x16
  have x18 := dir c 7 50 rfl rfl hyp
  have x19 := bc c 19 5 38 true true x17 x18
  have x20 := copied c 27 50 rfl x15 x19
  have x21 := bv c 27 50 false x20
  have x22 := bv c 191 27 true x9
  have x23 := dir c 5 70 rfl rfl x2
  have x24 := refl c 6
  have x25 := refl c 12
  have x26 := dir c 3 56 rfl rfl x25
  have x27 := bv c 1 54 true x26
  have x28 := dir c 3 81 rfl rfl x25
  have x29 := bc c 54 1 79 true true x27 x28
  have x30 := copied c 56 81 rfl x25 x29
  have x31 := copied c 62 85 rfl x24 x30
  have x32 := bc c 191 62 85 true false x23 x31
  have x33 := bc c 27 191 85 true true x22 x32
  have x34 := bc c 50 27 85 false false x21 x33
  have x35 := follow c 52 91 rfl x14 x34
  have x36 := chain c 1 11 5 x13 x35
  have x37 := clash c 1 5 (d1_5 c) x36
  exact x37

theorem d1_11 : ¬eq c 1 11 := by
  intro hyp
  have x0 := refl c 5
  have x1 := dir c 1 2 rfl rfl x0
  have x2 := bv c 187 0 true x1
  have x3 := dir c 1 92 rfl rfl x0
  have x4 := refl c 0
  have x5 := refl c 2
  have x6 := dir c 1 55 rfl rfl x0
  have x7 := bc c 0 187 47 true true x2 x6
  have x8 := copied c 2 55 rfl x0 x7
  have x9 := bv c 2 55 false x8
  have x10 := dir c 1 46 rfl rfl x0
  have x11 := bc c 0 187 44 true true x2 x10
  have x12 := copied c 2 46 rfl x0 x11
  have x13 := bc c 55 2 46 false false x9 x12
  have x14 := copied c 57 58 rfl x5 x13
  have x15 := bv c 57 58 false x14
  have x16 := dir c 1 80 rfl rfl x0
  have x17 := bc c 0 187 74 true true x2 x16
  have x18 := copied c 2 80 rfl x0 x17
  have x19 := bc c 55 2 80 false false x9 x18
  have x20 := copied c 57 82 rfl x5 x19
  have x21 := bc c 58 57 82 false false x15 x20
  have x22 := copied c 60 84 rfl x4 x21
  have x23 := bv c 60 84 false x22
  have x24 := dir c 1 106 rfl rfl x0
  have x25 := bc c 0 187 96 true true x2 x24
  have x26 := copied c 2 106 rfl x0 x25
  have x27 := bc c 55 2 106 false false x9 x26
  have x28 := copied c 57 108 rfl x5 x27
  have x29 := bc c 58 57 108 false false x15 x28
  have x30 := copied c 60 110 rfl x4 x29
  have x31 := bc c 84 60 110 false false x23 x30
  have x32 := bc c 187 84 110 true false x3 x31
  have x33 := bc c 0 187 110 true true x2 x32
  have x34 := rev c 1 11 hyp
  have x35 := separate c 7 54 rfl hyp (d1_5 c)
  have x36 := bv c 5 48 true x35
  have x37 := separate c 7 91 rfl hyp (d1_5 c)
  have x38 := refl c 6
  have x39 := refl c 12
  have x40 := dir c 3 56 rfl rfl x39
  have x41 := bv c 1 54 true x40
  have x42 := dir c 3 81 rfl rfl x39
  have x43 := bc c 54 1 79 true true x41 x42
  have x44 := copied c 56 81 rfl x39 x43
  have x45 := copied c 62 85 rfl x38 x44
  have x46 := bv c 62 85 false x45
  have x47 := bc c 5 85 62 true false x37 x46
  have x48 := bc c 48 5 62 true true x36 x47
  have x49 := follow c 54 70 rfl x34 x48
  have x50 := dir c 2 122 rfl rfl x49
  have x51 := impossible c 0 110 x33 x50
  exact x51

theorem d1_12 : ¬eq c 1 12 := by
  intro hyp
  have x0 := rev c 1 12 hyp
  have x1 := dir c 3 7 rfl rfl x0
  have x2 := bv c 1 5 true x1
  have x3 := refl c 12
  have x4 := dir c 3 56 rfl rfl x3
  have x5 := bc c 5 1 54 true true x2 x4
  have x6 := separate c 7 56 rfl hyp (d1_2 c)
  have x7 := impossible c 5 54 x5 x6
  exact x7

theorem d1_13 : ¬eq c 1 13 := by
  intro hyp
  have x0 := refl c 10
  have x1 := refl c 1
  have x2 := refl c 8
  have x3 := separate c 38 51 rfl x2 (d1_11 c)
  have x4 := bv c 30 29 true x3
  have x5 := output c 29 30 rfl x1 x4
  have x6 := bv c 27 26 true x5
  have x7 := separate c 29 72 rfl hyp (d1_2 c)
  have x8 := bc c 26 27 60 true true x6 x7
  have x9 := follow c 30 72 rfl hyp x8
  have x10 := rev c 10 2 x9
  have x11 := dir c 34 41 rfl rfl x10
  have x12 := bv c 220 35 true x11
  have x13 := dir c 34 71 rfl rfl x10
  have x14 := bc c 35 220 61 true true x12 x13
  have x15 := follow c 41 71 rfl x0 x14
  have x16 := rev c 3 13 x15
  have x17 := dir c 9 34 rfl rfl x9
  have x18 := refl c 2
  have x19 := dir c 33 34 rfl rfl x18
  have x20 := bv c 23 220 true x19
  have x21 := dir c 33 59 rfl rfl x18
  have x22 := dir c 33 43 rfl rfl x18
  have x23 := bc c 220 23 229 true true x20 x22
  have x24 := copied c 34 43 rfl x18 x23
  have x25 := bv c 34 43 false x24
  have x26 := refl c 3
  have x27 := dir c 10 42 rfl rfl x26
  have x28 := bv c 2 34 true x27
  have x29 := refl c 5
  have x30 := dir c 1 2 rfl rfl x29
  have x31 := bv c 187 0 true x30
  have x32 := dir c 1 55 rfl rfl x29
  have x33 := bc c 0 187 47 true true x31 x32
  have x34 := copied c 2 55 rfl x29 x33
  have x35 := bc c 34 2 55 true false x28 x34
  have x36 := bc c 43 34 55 false true x25 x35
  have x37 := bc c 23 43 55 true true x21 x36
  have x38 := bc c 220 23 55 true false x20 x37
  have x39 := bc c 3 220 55 true true x17 x38
  have x40 := follow c 9 57 rfl x9 x39
  have x41 := chain c 13 3 2 x16 x40
  have x42 := chain c 1 13 2 hyp x41
  have x43 := clash c 1 2 (d1_2 c) x42
  exact x43

theorem d1_14 : ¬eq c 1 14 := by
  intro hyp
  have x0 := refl c 14
  have x1 := dir c 11 21 rfl rfl x0
  have x2 := bv c 9 11 true x1
  have x3 := rev c 1 14 hyp
  have x4 := dir c 11 30 rfl rfl x3
  have x5 := bc c 11 9 26 true true x2 x4
  have x6 := dir c 11 29 rfl rfl x3
  have x7 := bc c 11 9 27 true true x2 x6
  have x8 := copied c 21 29 rfl x3 x7
  have x9 := refl c 8
  have x10 := separate c 38 51 rfl x9 (d1_11 c)
  have x11 := bv c 30 29 true x10
  have x12 := bc c 21 29 30 false true x8 x11
  have x13 := output c 21 30 rfl x3 x12
  have x14 := impossible c 11 26 x5 x13
  exact x14

theorem d1_15 : ¬eq c 1 15 := by
  intro hyp
  have x0 := rev c 1 15 hyp
  have x1 := dir c 12 29 rfl rfl x0
  have x2 := bv c 8 27 true x1
  have x3 := dir c 12 30 rfl rfl x0
  have x4 := bc c 27 8 26 true true x2 x3
  have x5 := refl c 1
  have x6 := refl c 8
  have x7 := separate c 38 51 rfl x6 (d1_11 c)
  have x8 := bv c 30 29 true x7
  have x9 := output c 29 30 rfl x5 x8
  have x10 := impossible c 27 26 x4 x9
  exact x10

theorem d2_3 : ¬eq c 2 3 := by
  intro hyp
  have x0 := refl c 5
  have x1 := dir c 1 2 rfl rfl x0
  have x2 := bv c 187 0 true x1
  have x3 := dir c 1 55 rfl rfl x0
  have x4 := bc c 0 187 47 true true x2 x3
  have x5 := copied c 2 55 rfl x0 x4
  have x6 := rev c 2 3 hyp
  have x7 := dir c 10 57 rfl rfl x6
  have x8 := impossible c 2 55 x5 x7
  exact x8

theorem d2_4 : ¬eq c 2 4 := by
  intro hyp
  have x0 := refl c 4
  have x1 := dir c 13 16 rfl rfl x0
  have x2 := bv c 7 6 true x1
  have x3 := rev c 2 4 hyp
  have x4 := dir c 13 34 rfl rfl x3
  have x5 := bc c 6 7 220 true true x2 x4
  have x6 := rvNot c 0 9 (d0_9 c)
  have x7 := separate c 16 34 rfl x3 x6
  have x8 := impossible c 6 220 x5 x7
  exact x8

theorem d2_5 : ¬eq c 2 5 := by
  intro hyp
  have x0 := refl c 5
  have x1 := dir c 1 2 rfl rfl x0
  have x2 := bv c 187 0 true x1
  have x3 := rev c 2 5 hyp
  have x4 := dir c 1 34 rfl rfl x3
  have x5 := bc c 0 187 220 true true x2 x4
  have x6 := rvNot c 0 12 (d0_12 c)
  have x7 := separate c 2 34 rfl x3 x6
  have x8 := impossible c 0 220 x5 x7
  exact x8

theorem d2_6 : ¬eq c 2 6 := by
  intro hyp
  have x0 := refl c 2
  have x1 := dir c 33 34 rfl rfl x0
  have x2 := bv c 23 220 true x1
  have x3 := dir c 33 61 rfl rfl hyp
  have x4 := bc c 220 23 57 true true x2 x3
  have x5 := separate c 34 61 rfl hyp (d0_6 c)
  have x6 := impossible c 220 57 x4 x5
  exact x6

theorem d2_7 : ¬eq c 2 7 := by
  intro hyp
  have x0 := rev c 2 7 hyp
  have x1 := dir c 5 33 rfl rfl x0
  have x2 := bv c 191 23 true x1
  have x3 := rvNot c 0 8 (d0_8 c)
  have x4 := separate c 5 34 rfl x0 x3
  have x5 := bc c 23 191 220 true true x2 x4
  have x6 := refl c 2
  have x7 := dir c 33 34 rfl rfl x6
  have x8 := impossible c 23 220 x5 x7
  exact x8

theorem d2_8 : ¬eq c 2 8 := by
  intro hyp
  have x0 := rev c 2 8 hyp
  have x1 := separate c 6 33 rfl x0 (d1_2 c)
  have x2 := bv c 192 23 true x1
  have x3 := dir c 6 34 rfl rfl x0
  have x4 := bc c 23 192 220 true true x2 x3
  have x5 := refl c 2
  have x6 := dir c 33 34 rfl rfl x5
  have x7 := impossible c 23 220 x4 x6
  exact x7

theorem d2_9 : ¬eq c 2 9 := by
  intro hyp
  have x0 := refl c 14
  have x1 := dir c 11 170 rfl rfl x0
  have x2 := dir c 21 23 rfl rfl x0
  have x3 := bv c 11 209 true x2
  have x4 := dir c 21 144 rfl rfl x0
  have x5 := bc c 209 11 142 true true x3 x4
  have x6 := copied c 23 144 rfl x0 x5
  have x7 := bv c 23 144 false x6
  have x8 := refl c 2
  have x9 := dir c 33 34 rfl rfl x8
  have x10 := bc c 144 23 220 false true x7 x9
  have x11 := bc c 9 144 220 true true x1 x10
  have x12 := refl c 9
  have x13 := rev c 2 9 hyp
  have x14 := dir c 20 34 rfl rfl x13
  have x15 := dir c 18 34 rfl rfl x13
  have x16 := bv c 16 220 true x15
  have x17 := refl c 4
  have x18 := dir c 13 16 rfl rfl x17
  have x19 := bv c 7 6 true x18
  have x20 := dir c 13 161 rfl rfl x17
  have x21 := bc c 6 7 135 true true x19 x20
  have x22 := copied c 16 161 rfl x17 x21
  have x23 := bc c 220 16 161 true false x16 x22
  have x24 := bc c 14 220 161 true true x14 x23
  have x25 := follow c 20 163 rfl x12 x24
  have x26 := chain c 14 9 2 x25 x13
  have x27 := rvNot c 0 15 (d0_15 c)
  have x28 := separate c 11 34 rfl x26 x27
  have x29 := impossible c 9 220 x11 x28
  exact x29

theorem d2_10 : ¬eq c 2 10 := by
  intro hyp
  have x0 := rev c 2 10 hyp
  have x1 := rvNot c 2 3 (d2_3 c)
  have x2 := separate c 9 33 rfl x0 x1
  have x3 := bv c 3 23 true x2
  have x4 := dir c 9 34 rfl rfl x0
  have x5 := bc c 23 3 220 true true x3 x4
  have x6 := refl c 2
  have x7 := dir c 33 34 rfl rfl x6
  have x8 := impossible c 23 220 x5 x7
  exact x8

theorem d2_11 : ¬eq c 2 11 := by
  intro hyp
  have x0 := refl c 2
  have x1 := dir c 33 34 rfl rfl x0
  have x2 := bv c 23 220 true x1
  have x3 := separate c 33 54 rfl hyp (d2_5 c)
  have x4 := bc c 220 23 48 true true x2 x3
  have x5 := dir c 34 54 rfl rfl hyp
  have x6 := impossible c 220 48 x4 x5
  exact x6

theorem d2_12 : ¬eq c 2 12 := by
  intro hyp
  have x0 := rev c 2 12 hyp
  have x1 := dir c 3 33 rfl rfl x0
  have x2 := bv c 1 23 true x1
  have x3 := rvNot c 0 6 (d0_6 c)
  have x4 := separate c 3 34 rfl x0 x3
  have x5 := bc c 23 1 220 true true x2 x4
  have x6 := refl c 2
  have x7 := dir c 33 34 rfl rfl x6
  have x8 := impossible c 23 220 x5 x7
  exact x8

theorem d2_13 : ¬eq c 2 13 := by
  intro hyp
  have x0 := refl c 10
  have x1 := refl c 12
  have x2 := dir c 3 56 rfl rfl x1
  have x3 := dir c 47 56 rfl rfl x1
  have x4 := bv c 45 54 true x3
  have x5 := bc c 1 54 45 true true x2 x4
  have x6 := copied c 3 47 rfl x1 x5
  have x7 := refl c 5
  have x8 := dir c 1 55 rfl rfl x7
  have x9 := bv c 187 47 true x8
  have x10 := dir c 1 80 rfl rfl x7
  have x11 := refl c 0
  have x12 := refl c 2
  have x13 := dir c 1 2 rfl rfl x7
  have x14 := bv c 187 0 true x13
  have x15 := bc c 0 187 47 true true x14 x8
  have x16 := copied c 2 55 rfl x7 x15
  have x17 := bv c 2 55 false x16
  have x18 := dir c 1 46 rfl rfl x7
  have x19 := bc c 0 187 44 true true x14 x18
  have x20 := copied c 2 46 rfl x7 x19
  have x21 := bc c 55 2 46 false false x17 x20
  have x22 := copied c 57 58 rfl x12 x21
  have x23 := bv c 57 58 false x22
  have x24 := refl c 3
  have x25 := dir c 10 42 rfl rfl x24
  have x26 := dir c 33 34 rfl rfl x12
  have x27 := bv c 23 220 true x26
  have x28 := dir c 33 43 rfl rfl x12
  have x29 := bc c 220 23 229 true true x27 x28
  have x30 := copied c 34 43 rfl x12 x29
  have x31 := dir c 33 59 rfl rfl x12
  have x32 := bv c 23 43 true x31
  have x33 := dir c 34 72 rfl rfl hyp
  have x34 := bc c 23 220 60 true true x26 x33
  have x35 := bc c 43 23 60 true false x32 x34
  have x36 := bc c 34 43 60 false true x30 x35
  have x37 := bc c 2 34 60 true true x25 x36
  have x38 := bc c 55 2 60 false false x17 x37
  have x39 := copied c 57 72 rfl hyp x38
  have x40 := bc c 58 57 72 false false x23 x39
  have x41 := copied c 60 74 rfl x11 x40
  have x42 := bv c 60 74 false x41
  have x43 := bv c 220 60 true x33
  have x44 := dir c 34 185 rfl rfl hyp
  have x45 := refl c 6
  have x46 := refl c 14
  have x47 := dir c 11 21 rfl rfl x46
  have x48 := bv c 9 11 true x47
  have x49 := dir c 11 169 rfl rfl x46
  have x50 := bc c 11 9 147 true true x48 x49
  have x51 := copied c 21 169 rfl x46 x50
  have x52 := bv c 21 169 false x51
  have x53 := dir c 11 167 rfl rfl x46
  have x54 := bc c 11 9 153 true true x48 x53
  have x55 := copied c 21 167 rfl x46 x54
  have x56 := bc c 169 21 167 false false x52 x55
  have x57 := copied c 175 177 rfl x45 x56
  have x58 := bv c 175 177 false x57
  have x59 := dir c 11 166 rfl rfl x46
  have x60 := bc c 11 9 156 true true x48 x59
  have x61 := copied c 21 166 rfl x46 x60
  have x62 := bc c 169 21 166 false false x52 x61
  have x63 := copied c 175 178 rfl x45 x62
  have x64 := bc c 177 175 178 false false x58 x63
  have x65 := bc c 220 177 178 true false x44 x64
  have x66 := bc c 60 220 178 true true x43 x65
  have x67 := bc c 74 60 178 false false x42 x66
  have x68 := bc c 187 74 178 true false x10 x67
  have x69 := bc c 47 187 178 true true x9 x68
  have x70 := bc c 3 47 178 false false x6 x69
  have x71 := follow c 9 184 rfl x0 x70
  have x72 := rev c 3 13 x71
  have x73 := chain c 2 13 3 hyp x72
  have x74 := clash c 2 3 (d2_3 c) x73
  exact x74

theorem d2_14 : ¬eq c 2 14 := by
  intro hyp
  have x0 := refl c 14
  have x1 := dir c 11 21 rfl rfl x0
  have x2 := bv c 9 11 true x1
  have x3 := rev c 2 14 hyp
  have x4 := rvNot c 0 15 (d0_15 c)
  have x5 := separate c 11 34 rfl x3 x4
  have x6 := bc c 11 9 220 true true x2 x5
  have x7 := dir c 21 34 rfl rfl x3
  have x8 := impossible c 11 220 x6 x7
  exact x8

theorem d2_15 : ¬eq c 2 15 := by
  intro hyp
  have x0 := rev c 2 15 hyp
  have x1 := dir c 12 33 rfl rfl x0
  have x2 := bv c 8 23 true x1
  have x3 := rvNot c 0 4 (d0_4 c)
  have x4 := separate c 12 34 rfl x0 x3
  have x5 := bc c 23 8 220 true true x2 x4
  have x6 := refl c 2
  have x7 := dir c 33 34 rfl rfl x6
  have x8 := impossible c 23 220 x5 x7
  exact x8

theorem d3_4 : ¬eq c 3 4 := by
  intro hyp
  have x0 := dir c 10 13 rfl rfl hyp
  have x1 := bv c 2 7 true x0
  have x2 := refl c 3
  have x3 := dir c 10 32 rfl rfl x2
  have x4 := bc c 7 2 24 true true x1 x3
  have x5 := rev c 3 4 hyp
  have x6 := rvNot c 2 14 (d2_14 c)
  have x7 := separate c 13 32 rfl x5 x6
  have x8 := impossible c 7 24 x4 x7
  exact x8

theorem d3_5 : ¬eq c 3 5 := by
  intro hyp
  have x0 := refl c 5
  have x1 := dir c 1 2 rfl rfl x0
  have x2 := bv c 187 0 true x1
  have x3 := rev c 3 5 hyp
  have x4 := rvNot c 2 5 (d2_5 c)
  have x5 := separate c 1 32 rfl x3 x4
  have x6 := bc c 0 187 24 true true x2 x5
  have x7 := dir c 2 32 rfl rfl x3
  have x8 := impossible c 0 24 x6 x7
  exact x8

theorem d3_6 : ¬eq c 3 6 := by
  intro hyp
  have x0 := refl c 4
  have x1 := dir c 13 161 rfl rfl x0
  have x2 := refl c 8
  have x3 := rvNot c 1 11 (d1_11 c)
  have x4 := separate c 51 66 rfl x2 x3
  have x5 := bv c 29 28 true x4
  have x6 := separate c 51 135 rfl x2 x3
  have x7 := bc c 28 29 17 true true x5 x6
  have x8 := copied c 66 135 rfl x2 x7
  have x9 := bv c 66 135 false x8
  have x10 := separate c 51 116 rfl x2 x3
  have x11 := bv c 29 66 true x10
  have x12 := separate c 38 51 rfl x2 (d1_11 c)
  have x13 := bv c 30 29 true x12
  have x14 := refl c 1
  have x15 := rev c 3 6 hyp
  have x16 := dir c 26 32 rfl rfl x15
  have x17 := refl c 3
  have x18 := dir c 10 32 rfl rfl x17
  have x19 := bv c 2 24 true x18
  have x20 := refl c 5
  have x21 := dir c 1 2 rfl rfl x20
  have x22 := bv c 187 0 true x21
  have x23 := dir c 1 127 rfl rfl x20
  have x24 := bc c 0 187 125 true true x22 x23
  have x25 := copied c 2 127 rfl x20 x24
  have x26 := bc c 24 2 127 true false x19 x25
  have x27 := bc c 20 24 127 true true x16 x26
  have x28 := copied c 26 143 rfl x15 x27
  have x29 := dir c 32 36 rfl rfl hyp
  have x30 := bv c 24 32 true x29
  have x31 := bc c 32 24 127 true true x30 x26
  have x32 := copied c 36 143 rfl x15 x31
  have x33 := bv c 36 143 false x32
  have x34 := bc c 26 143 36 false false x28 x33
  have x35 := copied c 30 40 rfl x14 x34
  have x36 := dir c 32 48 rfl rfl hyp
  have x37 := bv c 24 40 true x36
  have x38 := dir c 32 178 rfl rfl hyp
  have x39 := refl c 14
  have x40 := dir c 11 21 rfl rfl x39
  have x41 := bv c 9 11 true x40
  have x42 := dir c 11 166 rfl rfl x39
  have x43 := bc c 11 9 156 true true x41 x42
  have x44 := copied c 21 166 rfl x39 x43
  have x45 := bv c 21 166 false x44
  have x46 := refl c 12
  have x47 := dir c 25 56 rfl rfl x46
  have x48 := bc c 166 21 54 false true x45 x47
  have x49 := bc c 24 166 54 true true x38 x48
  have x50 := bc c 40 24 54 true false x37 x49
  have x51 := bc c 30 40 54 false true x35 x50
  have x52 := bc c 29 30 54 true true x13 x51
  have x53 := bc c 66 29 54 true false x11 x52
  have x54 := bc c 135 66 54 false true x9 x53
  have x55 := bc c 7 135 54 true true x1 x54
  have x56 := refl c 15
  have x57 := dir c 11 22 rfl rfl x39
  have x58 := bc c 11 9 10 true true x41 x57
  have x59 := copied c 21 22 rfl x39 x58
  have x60 := bv c 21 22 false x59
  have x61 := bv c 24 166 true x38
  have x62 := bv c 30 40 false x35
  have x63 := refl c 6
  have x64 := dir c 32 129 rfl rfl hyp
  have x65 := bc c 32 24 121 true true x30 x64
  have x66 := copied c 36 129 rfl x63 x65
  have x67 := bc c 143 36 129 false false x33 x66
  have x68 := bc c 26 143 129 false false x28 x67
  have x69 := copied c 30 141 rfl x14 x68
  have x70 := bc c 40 30 141 false false x62 x69
  have x71 := bc c 24 40 141 true false x36 x70
  have x72 := bc c 166 24 141 true true x61 x71
  have x73 := bc c 21 166 141 false false x44 x72
  have x74 := bc c 22 21 141 false false x60 x73
  have x75 := follow c 24 145 rfl x56 x74
  have x76 := rev c 12 4 x75
  have x77 := rvNot c 2 14 (d2_14 c)
  have x78 := separate c 13 56 rfl x76 x77
  have x79 := impossible c 7 54 x55 x78
  exact x79

theorem d3_7 : ¬eq c 3 7 := by
  intro hyp
  have x0 := rev c 3 7 hyp
  have x1 := dir c 27 32 rfl rfl x0
  have x2 := refl c 3
  have x3 := dir c 10 32 rfl rfl x2
  have x4 := bv c 2 24 true x3
  have x5 := refl c 5
  have x6 := dir c 1 2 rfl rfl x5
  have x7 := bv c 187 0 true x6
  have x8 := dir c 1 127 rfl rfl x5
  have x9 := bc c 0 187 125 true true x7 x8
  have x10 := copied c 2 127 rfl x5 x9
  have x11 := bc c 24 2 127 true false x4 x10
  have x12 := bc c 19 24 127 true true x1 x11
  have x13 := copied c 27 143 rfl x0 x12
  have x14 := dir c 32 37 rfl rfl hyp
  have x15 := bv c 24 31 true x14
  have x16 := bc c 31 24 127 true true x15 x11
  have x17 := copied c 37 143 rfl x0 x16
  have x18 := bv c 37 143 false x17
  have x19 := bc c 27 143 37 false false x13 x18
  have x20 := refl c 1
  have x21 := refl c 8
  have x22 := rvNot c 1 11 (d1_11 c)
  have x23 := separate c 51 116 rfl x21 x22
  have x24 := separate c 51 66 rfl x21 x22
  have x25 := bv c 29 28 true x24
  have x26 := bc c 28 29 66 true true x25 x23
  have x27 := copied c 66 116 rfl x21 x26
  have x28 := dir c 32 134 rfl rfl hyp
  have x29 := bv c 24 116 true x28
  have x30 := dir c 32 49 rfl rfl hyp
  have x31 := bc c 116 24 39 true true x29 x30
  have x32 := bc c 66 116 39 false false x27 x31
  have x33 := bc c 29 66 39 true false x23 x32
  have x34 := output c 29 39 rfl x20 x33
  have x35 := impossible c 27 37 x19 x34
  exact x35

theorem d3_8 : ¬eq c 3 8 := by
  intro hyp
  have x0 := rev c 3 8 hyp
  have x1 := dir c 6 10 rfl rfl x0
  have x2 := bv c 192 2 true x1
  have x3 := separate c 6 32 rfl x0 (d1_2 c)
  have x4 := bc c 2 192 24 true true x2 x3
  have x5 := refl c 3
  have x6 := dir c 10 32 rfl rfl x5
  have x7 := impossible c 2 24 x4 x6
  exact x7

theorem d3_9 : ¬eq c 3 9 := by
  intro hyp
  have x0 := dir c 10 17 rfl rfl hyp
  have x1 := bv c 2 203 true x0
  have x2 := refl c 3
  have x3 := dir c 10 32 rfl rfl x2
  have x4 := bc c 203 2 24 true true x1 x3
  have x5 := rev c 3 9 hyp
  have x6 := rvNot c 2 9 (d2_9 c)
  have x7 := separate c 17 32 rfl x5 x6
  have x8 := impossible c 203 24 x4 x7
  exact x8

theorem d3_10 : ¬eq c 3 10 := by
  intro hyp
  have x0 := rev c 3 10 hyp
  have x1 := dir c 9 10 rfl rfl x0
  have x2 := bv c 3 2 true x1
  have x3 := rvNot c 2 3 (d2_3 c)
  have x4 := separate c 9 32 rfl x0 x3
  have x5 := bc c 2 3 24 true true x2 x4
  have x6 := refl c 3
  have x7 := dir c 10 32 rfl rfl x6
  have x8 := impossible c 2 24 x5 x7
  exact x8

theorem d3_11 : ¬eq c 3 11 := by
  intro hyp
  have x0 := refl c 3
  have x1 := dir c 10 32 rfl rfl x0
  have x2 := bv c 2 24 true x1
  have x3 := dir c 10 52 rfl rfl hyp
  have x4 := bc c 24 2 50 true true x2 x3
  have x5 := separate c 32 52 rfl hyp (d2_11 c)
  have x6 := impossible c 24 50 x4 x5
  exact x6

theorem d3_12 : ¬eq c 3 12 := by
  intro hyp
  have x0 := refl c 14
  have x1 := dir c 11 21 rfl rfl x0
  have x2 := bv c 9 11 true x1
  have x3 := dir c 11 170 rfl rfl x0
  have x4 := dir c 21 23 rfl rfl x0
  have x5 := bv c 11 209 true x4
  have x6 := dir c 21 144 rfl rfl x0
  have x7 := bc c 209 11 142 true true x5 x6
  have x8 := copied c 23 144 rfl x0 x7
  have x9 := bv c 23 144 false x8
  have x10 := refl c 2
  have x11 := dir c 33 59 rfl rfl x10
  have x12 := dir c 33 34 rfl rfl x10
  have x13 := bv c 23 220 true x12
  have x14 := dir c 33 43 rfl rfl x10
  have x15 := bc c 220 23 229 true true x13 x14
  have x16 := copied c 34 43 rfl x10 x15
  have x17 := bv c 34 43 false x16
  have x18 := rev c 3 12 hyp
  have x19 := dir c 3 42 rfl rfl x18
  have x20 := bv c 1 34 true x19
  have x21 := dir c 3 32 rfl rfl x18
  have x22 := dir c 25 32 rfl rfl x18
  have x23 := bv c 21 24 true x22
  have x24 := dir c 11 169 rfl rfl x0
  have x25 := bc c 11 9 147 true true x2 x24
  have x26 := copied c 21 169 rfl x0 x25
  have x27 := bc c 24 21 169 true false x23 x26
  have x28 := bc c 1 24 169 true true x21 x27
  have x29 := bc c 34 1 169 true false x20 x28
  have x30 := bc c 43 34 169 false true x17 x29
  have x31 := bc c 23 43 169 true true x11 x30
  have x32 := bc c 144 23 169 false false x9 x31
  have x33 := bc c 9 144 169 true false x3 x32
  have x34 := bc c 11 9 169 true true x2 x33
  have x35 := refl c 3
  have x36 := dir c 10 32 rfl rfl x35
  have x37 := bv c 2 24 true x36
  have x38 := refl c 5
  have x39 := dir c 1 2 rfl rfl x38
  have x40 := bv c 187 0 true x39
  have x41 := dir c 1 127 rfl rfl x38
  have x42 := bc c 0 187 125 true true x40 x41
  have x43 := copied c 2 127 rfl x38 x42
  have x44 := bc c 24 2 127 true false x37 x43
  have x45 := bc c 21 24 127 true true x22 x44
  have x46 := follow c 25 143 rfl x18 x45
  have x47 := rev c 6 14 x46
  have x48 := dir c 21 175 rfl rfl x47
  have x49 := impossible c 11 169 x34 x48
  exact x49

theorem d3_13 : ¬eq c 3 13 := by
  intro hyp
  have x0 := refl c 3
  have x1 := dir c 10 32 rfl rfl x0
  have x2 := bv c 2 24 true x1
  have x3 := dir c 10 185 rfl rfl hyp
  have x4 := bc c 24 2 177 true true x2 x3
  have x5 := separate c 32 185 rfl hyp (d2_13 c)
  have x6 := impossible c 24 177 x4 x5
  exact x6

theorem d3_14 : ¬eq c 3 14 := by
  intro hyp
  have x0 := dir c 10 21 rfl rfl hyp
  have x1 := bv c 2 11 true x0
  have x2 := refl c 3
  have x3 := dir c 10 32 rfl rfl x2
  have x4 := bc c 11 2 24 true true x1 x3
  have x5 := rev c 3 14 hyp
  have x6 := rvNot c 2 14 (d2_14 c)
  have x7 := separate c 21 32 rfl x5 x6
  have x8 := impossible c 11 24 x4 x7
  exact x8

theorem d3_15 : ¬eq c 3 15 := by
  intro hyp
  have x0 := rev c 3 15 hyp
  have x1 := dir c 12 32 rfl rfl x0
  have x2 := refl c 3
  have x3 := dir c 10 32 rfl rfl x2
  have x4 := bv c 2 24 true x3
  have x5 := refl c 5
  have x6 := dir c 1 2 rfl rfl x5
  have x7 := bv c 187 0 true x6
  have x8 := dir c 1 127 rfl rfl x5
  have x9 := bc c 0 187 125 true true x7 x8
  have x10 := copied c 2 127 rfl x5 x9
  have x11 := bc c 24 2 127 true false x4 x10
  have x12 := bc c 8 24 127 true true x1 x11
  have x13 := copied c 12 143 rfl x0 x12
  have x14 := copied c 10 143 rfl x2 x10
  have x15 := bv c 10 143 false x14
  have x16 := refl c 14
  have x17 := dir c 11 22 rfl rfl x16
  have x18 := bv c 9 10 true x17
  have x19 := dir c 11 21 rfl rfl x16
  have x20 := bc c 10 9 11 true true x18 x19
  have x21 := bc c 143 10 11 false false x15 x20
  have x22 := bc c 12 143 11 false false x13 x21
  have x23 := dir c 14 21 rfl rfl x16
  have x24 := impossible c 12 11 x22 x23
  exact x24

theorem d4_5 : ¬eq c 4 5 := by
  intro hyp
  have x0 := refl c 5
  have x1 := dir c 1 2 rfl rfl x0
  have x2 := dir c 2 126 rfl rfl x0
  have x3 := refl c 10
  have x4 := rvNot c 3 13 (d3_13 c)
  have x5 := separate c 71 122 rfl x3 x4
  have x6 := bv c 61 110 true x5
  have x7 := separate c 71 142 rfl x3 x4
  have x8 := bc c 110 61 128 true true x6 x7
  have x9 := copied c 122 142 rfl x3 x8
  have x10 := refl c 14
  have x11 := dir c 21 144 rfl rfl x10
  have x12 := bv c 11 142 true x11
  have x13 := dir c 11 21 rfl rfl x10
  have x14 := bv c 9 11 true x13
  have x15 := bc c 142 11 9 true true x12 x14
  have x16 := bc c 122 142 9 false false x9 x15
  have x17 := bc c 0 122 9 true false x2 x16
  have x18 := bc c 187 0 9 true true x1 x17
  have x19 := rev c 4 5 hyp
  have x20 := dir c 2 13 rfl rfl x19
  have x21 := bv c 0 7 true x20
  have x22 := dir c 2 45 rfl rfl x0
  have x23 := bc c 7 0 41 true true x21 x22
  have x24 := follow c 13 45 rfl hyp x23
  have x25 := rev c 14 5 x24
  have x26 := dir c 1 11 rfl rfl x25
  have x27 := impossible c 187 9 x18 x26
  exact x27

theorem d4_6 : ¬eq c 4 6 := by
  intro hyp
  have x0 := refl c 12
  have x1 := dir c 3 56 rfl rfl x0
  have x2 := dir c 25 56 rfl rfl x0
  have x3 := bv c 21 54 true x2
  have x4 := refl c 14
  have x5 := dir c 11 21 rfl rfl x4
  have x6 := bv c 9 11 true x5
  have x7 := dir c 11 166 rfl rfl x4
  have x8 := bc c 11 9 156 true true x6 x7
  have x9 := copied c 21 166 rfl x4 x8
  have x10 := dir c 13 178 rfl rfl hyp
  have x11 := bv c 7 166 true x10
  have x12 := refl c 4
  have x13 := dir c 13 16 rfl rfl x12
  have x14 := bc c 166 7 6 true true x11 x13
  have x15 := bc c 21 166 6 false false x9 x14
  have x16 := bc c 54 21 6 true false x3 x15
  have x17 := bc c 1 54 6 true true x1 x16
  have x18 := refl c 15
  have x19 := dir c 11 22 rfl rfl x4
  have x20 := bc c 11 9 10 true true x6 x19
  have x21 := copied c 21 22 rfl x4 x20
  have x22 := bv c 21 22 false x21
  have x23 := dir c 13 161 rfl rfl x12
  have x24 := refl c 8
  have x25 := rvNot c 1 11 (d1_11 c)
  have x26 := separate c 51 66 rfl x24 x25
  have x27 := bv c 29 28 true x26
  have x28 := separate c 51 135 rfl x24 x25
  have x29 := bc c 28 29 17 true true x27 x28
  have x30 := copied c 66 135 rfl x24 x29
  have x31 := bv c 66 135 false x30
  have x32 := separate c 51 116 rfl x24 x25
  have x33 := bv c 29 66 true x32
  have x34 := separate c 38 51 rfl x24 (d1_11 c)
  have x35 := bv c 30 29 true x34
  have x36 := refl c 1
  have x37 := bv c 7 6 true x13
  have x38 := dir c 13 26 rfl rfl hyp
  have x39 := bc c 6 7 20 true true x37 x38
  have x40 := copied c 16 26 rfl hyp x39
  have x41 := bv c 16 26 false x40
  have x42 := dir c 13 129 rfl rfl hyp
  have x43 := bc c 6 7 121 true true x37 x42
  have x44 := copied c 16 129 rfl hyp x43
  have x45 := bc c 26 16 129 false false x41 x44
  have x46 := copied c 30 141 rfl x36 x45
  have x47 := bc c 29 30 141 true false x35 x46
  have x48 := bc c 66 29 141 true true x33 x47
  have x49 := bc c 135 66 141 false false x31 x48
  have x50 := bc c 7 135 141 true false x23 x49
  have x51 := bc c 166 7 141 true true x11 x50
  have x52 := bc c 21 166 141 false false x9 x51
  have x53 := bc c 22 21 141 false false x22 x52
  have x54 := follow c 24 145 rfl x18 x53
  have x55 := refl c 10
  have x56 := separate c 9 71 rfl x55 (d3_13 c)
  have x57 := dir c 13 61 rfl rfl hyp
  have x58 := bc c 6 7 57 true true x37 x57
  have x59 := copied c 16 61 rfl hyp x58
  have x60 := bv c 16 61 false x59
  have x61 := bc c 3 61 16 true false x56 x60
  have x62 := output c 3 16 rfl x54 x61
  have x63 := impossible c 1 6 x17 x62
  exact x63

theorem d4_7 : ¬eq c 4 7 := by
  intro hyp
  have x0 := refl c 4
  have x1 := dir c 13 16 rfl rfl x0
  have x2 := bv c 7 6 true x1
  have x3 := dir c 13 27 rfl rfl hyp
  have x4 := bc c 6 7 19 true true x2 x3
  have x5 := copied c 16 27 rfl hyp x4
  have x6 := bv c 16 27 false x5
  have x7 := dir c 13 37 rfl rfl hyp
  have x8 := bc c 6 7 31 true true x2 x7
  have x9 := copied c 16 37 rfl hyp x8
  have x10 := refl c 1
  have x11 := dir c 13 49 rfl rfl hyp
  have x12 := output c 7 39 rfl x10 x11
  have x13 := bv c 5 37 true x12
  have x14 := dir c 13 134 rfl rfl hyp
  have x15 := refl c 8
  have x16 := rvNot c 1 11 (d1_11 c)
  have x17 := separate c 51 66 rfl x15 x16
  have x18 := bv c 29 28 true x17
  have x19 := separate c 51 116 rfl x15 x16
  have x20 := bc c 28 29 66 true true x18 x19
  have x21 := copied c 66 116 rfl x15 x20
  have x22 := bv c 66 116 false x21
  have x23 := bv c 29 66 true x19
  have x24 := separate c 38 51 rfl x15 (d1_11 c)
  have x25 := bv c 30 29 true x24
  have x26 := bc c 66 29 30 true true x23 x25
  have x27 := bc c 116 66 30 false false x22 x26
  have x28 := bc c 7 116 30 true false x14 x27
  have x29 := output c 7 30 rfl x10 x28
  have x30 := bc c 37 5 26 true true x13 x29
  have x31 := bc c 16 37 26 false false x9 x30
  have x32 := bc c 27 16 26 false false x6 x31
  have x33 := output c 29 30 rfl x10 x25
  have x34 := impossible c 27 26 x32 x33
  exact x34

theorem d4_8 : ¬eq c 4 8 := by
  intro hyp
  have x0 := rev c 4 8 hyp
  have x1 := separate c 6 13 rfl x0 (d1_14 c)
  have x2 := bv c 192 7 true x1
  have x3 := dir c 6 16 rfl rfl x0
  have x4 := bc c 7 192 6 true true x2 x3
  have x5 := refl c 4
  have x6 := dir c 13 16 rfl rfl x5
  have x7 := impossible c 7 6 x4 x6
  exact x7

theorem d4_9 : ¬eq c 4 9 := by
  intro hyp
  have x0 := refl c 9
  have x1 := dir c 16 17 rfl rfl hyp
  have x2 := bv c 6 203 true x1
  have x3 := dir c 16 20 rfl rfl hyp
  have x4 := bc c 203 6 14 true true x2 x3
  have x5 := follow c 17 20 rfl x0 x4
  have x6 := chain c 4 9 14 hyp x5
  have x7 := refl c 4
  have x8 := dir c 13 16 rfl rfl x7
  have x9 := dir c 16 165 rfl rfl hyp
  have x10 := refl c 14
  have x11 := dir c 21 23 rfl rfl x10
  have x12 := bv c 11 209 true x11
  have x13 := dir c 21 159 rfl rfl x10
  have x14 := bc c 209 11 157 true true x12 x13
  have x15 := copied c 23 159 rfl x10 x14
  have x16 := bv c 23 159 false x15
  have x17 := dir c 21 144 rfl rfl x10
  have x18 := bc c 209 11 142 true true x12 x17
  have x19 := copied c 23 144 rfl x10 x18
  have x20 := dir c 11 170 rfl rfl x10
  have x21 := bv c 9 144 true x20
  have x22 := dir c 11 21 rfl rfl x10
  have x23 := bc c 144 9 11 true true x21 x22
  have x24 := bc c 23 144 11 false false x19 x23
  have x25 := bc c 159 23 11 false false x16 x24
  have x26 := bc c 6 159 11 true false x9 x25
  have x27 := bc c 7 6 11 true true x8 x26
  have x28 := copied c 13 21 rfl x6 x27
  have x29 := bv c 9 11 true x22
  have x30 := dir c 11 22 rfl rfl x10
  have x31 := bc c 11 9 10 true true x29 x30
  have x32 := copied c 21 22 rfl x10 x31
  have x33 := bc c 13 21 22 false false x28 x32
  have x34 := refl c 15
  have x35 := dir c 16 19 rfl rfl hyp
  have x36 := bv c 6 15 true x35
  have x37 := refl c 2
  have x38 := dir c 33 59 rfl rfl x37
  have x39 := dir c 33 34 rfl rfl x37
  have x40 := bv c 23 220 true x39
  have x41 := dir c 33 43 rfl rfl x37
  have x42 := bc c 220 23 229 true true x40 x41
  have x43 := copied c 34 43 rfl x37 x42
  have x44 := bv c 34 43 false x43
  have x45 := refl c 3
  have x46 := dir c 10 42 rfl rfl x45
  have x47 := bv c 2 34 true x46
  have x48 := dir c 10 32 rfl rfl x45
  have x49 := bc c 34 2 24 true true x47 x48
  have x50 := bc c 43 34 24 false false x44 x49
  have x51 := bc c 23 43 24 true false x38 x50
  have x52 := bc c 159 23 24 false true x16 x51
  have x53 := bc c 6 159 24 true true x9 x52
  have x54 := bc c 15 6 24 true false x36 x53
  have x55 := output c 15 24 rfl x34 x54
  have x56 := impossible c 13 22 x33 x55
  exact x56

theorem d4_10 : ¬eq c 4 10 := by
  intro hyp
  have x0 := rev c 4 10 hyp
  have x1 := separate c 9 13 rfl x0 (d3_14 c)
  have x2 := bv c 3 7 true x1
  have x3 := dir c 9 16 rfl rfl x0
  have x4 := bc c 7 3 6 true true x2 x3
  have x5 := refl c 4
  have x6 := dir c 13 16 rfl rfl x5
  have x7 := impossible c 7 6 x4 x6
  exact x7

theorem d4_11 : ¬eq c 4 11 := by
  intro hyp
  have x0 := refl c 11
  have x1 := dir c 16 52 rfl rfl hyp
  have x2 := bv c 6 50 true x1
  have x3 := dir c 16 54 rfl rfl hyp
  have x4 := bc c 50 6 48 true true x2 x3
  have x5 := follow c 52 54 rfl x0 x4
  have x6 := chain c 4 11 5 hyp x5
  have x7 := clash c 4 5 (d4_5 c) x6
  exact x7

theorem d4_12 : ¬eq c 4 12 := by
  intro hyp
  have x0 := rev c 4 12 hyp
  have x1 := dir c 3 13 rfl rfl x0
  have x2 := bv c 1 7 true x1
  have x3 := refl c 12
  have x4 := dir c 3 56 rfl rfl x3
  have x5 := bc c 7 1 54 true true x2 x4
  have x6 := rvNot c 2 14 (d2_14 c)
  have x7 := separate c 13 56 rfl hyp x6
  have x8 := impossible c 7 54 x5 x7
  exact x8

theorem d4_13 : ¬eq c 4 13 := by
  intro hyp
  have x0 := refl c 4
  have x1 := dir c 13 16 rfl rfl x0
  have x2 := bv c 7 6 true x1
  have x3 := rvNot c 2 14 (d2_14 c)
  have x4 := separate c 13 72 rfl hyp x3
  have x5 := bc c 6 7 60 true true x2 x4
  have x6 := dir c 16 72 rfl rfl hyp
  have x7 := impossible c 6 60 x5 x6
  exact x7

theorem d4_14 : ¬eq c 4 14 := by
  intro hyp
  have x0 := rev c 4 14 hyp
  have x1 := dir c 11 13 rfl rfl x0
  have x2 := bv c 9 7 true x1
  have x3 := refl c 14
  have x4 := dir c 11 22 rfl rfl x3
  have x5 := bc c 7 9 10 true true x2 x4
  have x6 := copied c 13 22 rfl hyp x5
  have x7 := refl c 15
  have x8 := separate c 15 24 rfl x7 (d4_12 c)
  have x9 := impossible c 13 22 x6 x8
  exact x9

theorem d4_15 : ¬eq c 4 15 := by
  intro hyp
  have x0 := rev c 4 15 hyp
  have x1 := dir c 12 13 rfl rfl x0
  have x2 := bv c 8 7 true x1
  have x3 := separate c 12 16 rfl x0 (d4_9 c)
  have x4 := bc c 7 8 6 true true x2 x3
  have x5 := refl c 4
  have x6 := dir c 13 16 rfl rfl x5
  have x7 := impossible c 7 6 x4 x6
  exact x7

theorem d5_6 : ¬eq c 5 6 := by
  intro hyp
  have x0 := refl c 1
  have x1 := refl c 5
  have x2 := dir c 1 2 rfl rfl x1
  have x3 := bv c 187 0 true x2
  have x4 := dir c 1 4 rfl rfl hyp
  have x5 := bc c 0 187 190 true true x3 x4
  have x6 := copied c 2 4 rfl hyp x5
  have x7 := bv c 2 4 false x6
  have x8 := dir c 1 36 rfl rfl hyp
  have x9 := bc c 0 187 32 true true x3 x8
  have x10 := copied c 2 36 rfl hyp x9
  have x11 := bc c 4 2 36 false false x7 x10
  have x12 := copied c 8 40 rfl x0 x11
  have x13 := dir c 1 48 rfl rfl hyp
  have x14 := bv c 187 40 true x13
  have x15 := dir c 1 178 rfl rfl hyp
  have x16 := refl c 14
  have x17 := dir c 11 21 rfl rfl x16
  have x18 := bv c 9 11 true x17
  have x19 := dir c 11 166 rfl rfl x16
  have x20 := bc c 11 9 156 true true x18 x19
  have x21 := copied c 21 166 rfl x16 x20
  have x22 := bv c 21 166 false x21
  have x23 := dir c 11 22 rfl rfl x16
  have x24 := bc c 11 9 10 true true x18 x23
  have x25 := copied c 21 22 rfl x16 x24
  have x26 := bc c 166 21 22 false false x22 x25
  have x27 := bc c 187 166 22 true false x15 x26
  have x28 := bc c 40 187 22 true true x14 x27
  have x29 := bc c 8 40 22 false false x12 x28
  have x30 := refl c 15
  have x31 := separate c 12 24 rfl x30 (d4_12 c)
  have x32 := impossible c 8 22 x29 x31
  exact x32

theorem d5_7 : ¬eq c 5 7 := by
  intro hyp
  have x0 := refl c 5
  have x1 := dir c 1 2 rfl rfl x0
  have x2 := bv c 187 0 true x1
  have x3 := dir c 1 5 rfl rfl hyp
  have x4 := bc c 0 187 191 true true x2 x3
  have x5 := copied c 2 5 rfl hyp x4
  have x6 := bv c 2 5 false x5
  have x7 := dir c 1 37 rfl rfl hyp
  have x8 := bc c 0 187 31 true true x2 x7
  have x9 := copied c 2 37 rfl hyp x8
  have x10 := bc c 5 2 37 false false x6 x9
  have x11 := refl c 1
  have x12 := dir c 1 27 rfl rfl hyp
  have x13 := bc c 0 187 19 true true x2 x12
  have x14 := copied c 2 27 rfl hyp x13
  have x15 := bc c 5 2 27 false false x6 x14
  have x16 := copied c 7 29 rfl x11 x15
  have x17 := refl c 8
  have x18 := rvNot c 1 11 (d1_11 c)
  have x19 := separate c 51 116 rfl x17 x18
  have x20 := separate c 51 66 rfl x17 x18
  have x21 := bv c 29 28 true x20
  have x22 := bc c 28 29 66 true true x21 x19
  have x23 := copied c 66 116 rfl x17 x22
  have x24 := dir c 1 134 rfl rfl hyp
  have x25 := bv c 187 116 true x24
  have x26 := dir c 1 49 rfl rfl hyp
  have x27 := bc c 116 187 39 true true x25 x26
  have x28 := bc c 66 116 39 false false x23 x27
  have x29 := bc c 29 66 39 true false x19 x28
  have x30 := bc c 7 29 39 false true x16 x29
  have x31 := output c 7 39 rfl x11 x30
  have x32 := impossible c 5 37 x10 x31
  exact x32

theorem d5_8 : ¬eq c 5 8 := by
  intro hyp
  have x0 := refl c 5
  have x1 := dir c 1 2 rfl rfl x0
  have x2 := bv c 187 0 true x1
  have x3 := rvNot c 1 5 (d1_5 c)
  have x4 := separate c 1 6 rfl hyp x3
  have x5 := bc c 0 187 192 true true x2 x4
  have x6 := dir c 2 6 rfl rfl hyp
  have x7 := impossible c 0 192 x5 x6
  exact x7

theorem d5_9 : ¬eq c 5 9 := by
  intro hyp
  have x0 := refl c 14
  have x1 := dir c 21 23 rfl rfl x0
  have x2 := bv c 11 209 true x1
  have x3 := dir c 21 159 rfl rfl x0
  have x4 := bc c 209 11 157 true true x2 x3
  have x5 := dir c 21 144 rfl rfl x0
  have x6 := bc c 209 11 142 true true x2 x5
  have x7 := copied c 23 144 rfl x0 x6
  have x8 := dir c 11 170 rfl rfl x0
  have x9 := bv c 9 144 true x8
  have x10 := dir c 11 21 rfl rfl x0
  have x11 := refl c 10
  have x12 := refl c 0
  have x13 := separate c 0 35 rfl x12 (d5_6 c)
  have x14 := bv c 186 33 true x13
  have x15 := separate c 0 74 rfl x12 (d5_6 c)
  have x16 := bc c 33 186 72 true true x14 x15
  have x17 := copied c 35 74 rfl x12 x16
  have x18 := refl c 5
  have x19 := dir c 1 80 rfl rfl x18
  have x20 := bv c 187 74 true x19
  have x21 := dir c 1 55 rfl rfl x18
  have x22 := refl c 12
  have x23 := rev c 5 9 hyp
  have x24 := dir c 2 17 rfl rfl hyp
  have x25 := bv c 0 203 true x24
  have x26 := dir c 2 45 rfl rfl x18
  have x27 := bc c 203 0 41 true true x25 x26
  have x28 := copied c 17 45 rfl x23 x27
  have x29 := bv c 17 45 false x28
  have x30 := dir c 2 126 rfl rfl x18
  have x31 := bc c 203 0 122 true true x25 x30
  have x32 := copied c 17 126 rfl x23 x31
  have x33 := bc c 45 17 126 false false x29 x32
  have x34 := copied c 47 128 rfl x22 x33
  have x35 := bc c 187 47 128 true false x21 x34
  have x36 := bc c 74 187 128 true true x20 x35
  have x37 := bc c 35 74 128 false false x17 x36
  have x38 := copied c 41 142 rfl x11 x37
  have x39 := bv c 41 142 false x38
  have x40 := bv c 0 41 true x26
  have x41 := dir c 2 165 rfl rfl hyp
  have x42 := bc c 41 0 159 true true x40 x41
  have x43 := bc c 142 41 159 false false x39 x42
  have x44 := bc c 11 142 159 true false x5 x43
  have x45 := bc c 9 11 159 true true x10 x44
  have x46 := bc c 144 9 159 true false x9 x45
  have x47 := bc c 23 144 159 false true x7 x46
  have x48 := output c 23 159 rfl x0 x47
  have x49 := impossible c 209 157 x4 x48
  exact x49

theorem d5_10 : ¬eq c 5 10 := by
  intro hyp
  have x0 := refl c 5
  have x1 := dir c 1 2 rfl rfl x0
  have x2 := bv c 187 0 true x1
  have x3 := rvNot c 3 5 (d3_5 c)
  have x4 := separate c 1 9 rfl hyp x3
  have x5 := bc c 0 187 3 true true x2 x4
  have x6 := dir c 2 9 rfl rfl hyp
  have x7 := impossible c 0 3 x5 x6
  exact x7

theorem d5_11 : ¬eq c 5 11 := by
  intro hyp
  have x0 := refl c 5
  have x1 := dir c 2 45 rfl rfl x0
  have x2 := bv c 0 41 true x1
  have x3 := dir c 2 54 rfl rfl hyp
  have x4 := bc c 41 0 48 true true x2 x3
  have x5 := copied c 45 54 rfl hyp x4
  have x6 := refl c 12
  have x7 := dir c 47 56 rfl rfl x6
  have x8 := impossible c 45 54 x5 x7
  exact x8

theorem d5_12 : ¬eq c 5 12 := by
  intro hyp
  have x0 := refl c 5
  have x1 := dir c 1 2 rfl rfl x0
  have x2 := bv c 187 0 true x1
  have x3 := rvNot c 2 5 (d2_5 c)
  have x4 := separate c 1 56 rfl hyp x3
  have x5 := bc c 0 187 54 true true x2 x4
  have x6 := dir c 2 56 rfl rfl hyp
  have x7 := impossible c 0 54 x5 x6
  exact x7

theorem d5_13 : ¬eq c 5 13 := by
  intro hyp
  have x0 := refl c 5
  have x1 := dir c 1 2 rfl rfl x0
  have x2 := bv c 187 0 true x1
  have x3 := rvNot c 2 5 (d2_5 c)
  have x4 := separate c 1 72 rfl hyp x3
  have x5 := bc c 0 187 60 true true x2 x4
  have x6 := dir c 2 72 rfl rfl hyp
  have x7 := impossible c 0 60 x5 x6
  exact x7

theorem d5_14 : ¬eq c 5 14 := by
  intro hyp
  have x0 := refl c 12
  have x1 := rev c 5 14 hyp
  have x2 := dir c 2 21 rfl rfl hyp
  have x3 := bv c 0 11 true x2
  have x4 := refl c 5
  have x5 := dir c 2 45 rfl rfl x4
  have x6 := bc c 11 0 41 true true x3 x5
  have x7 := copied c 21 45 rfl x1 x6
  have x8 := copied c 25 47 rfl x0 x7
  have x9 := dir c 1 55 rfl rfl x4
  have x10 := bv c 187 47 true x9
  have x11 := dir c 1 80 rfl rfl x4
  have x12 := refl c 0
  have x13 := separate c 0 35 rfl x12 (d5_6 c)
  have x14 := bv c 186 33 true x13
  have x15 := separate c 0 74 rfl x12 (d5_6 c)
  have x16 := bc c 33 186 72 true true x14 x15
  have x17 := copied c 35 74 rfl x12 x16
  have x18 := bv c 35 74 false x17
  have x19 := refl c 10
  have x20 := dir c 1 11 rfl rfl hyp
  have x21 := bv c 187 9 true x20
  have x22 := dir c 1 2 rfl rfl x4
  have x23 := bc c 187 0 41 true true x22 x5
  have x24 := bc c 9 187 41 true false x21 x23
  have x25 := output c 9 41 rfl x19 x24
  have x26 := bv c 3 35 true x25
  have x27 := separate c 9 71 rfl x19 (d3_13 c)
  have x28 := bc c 35 3 61 true true x26 x27
  have x29 := bc c 74 35 61 false false x18 x28
  have x30 := bc c 187 74 61 true false x11 x29
  have x31 := bc c 47 187 61 true true x10 x30
  have x32 := bc c 25 47 61 false false x8 x31
  have x33 := separate c 31 71 rfl x19 (d3_13 c)
  have x34 := impossible c 25 61 x32 x33
  exact x34

theorem d5_15 : ¬eq c 5 15 := by
  intro hyp
  have x0 := refl c 5
  have x1 := dir c 1 2 rfl rfl x0
  have x2 := bv c 187 0 true x1
  have x3 := dir c 1 12 rfl rfl hyp
  have x4 := bc c 0 187 8 true true x2 x3
  have x5 := rvNot c 4 12 (d4_12 c)
  have x6 := separate c 2 12 rfl hyp x5
  have x7 := impossible c 0 8 x4 x6
  exact x7

theorem d6_7 : ¬eq c 6 7 := by
  intro hyp
  have x0 := refl c 7
  have x1 := refl c 1
  have x2 := refl c 8
  have x3 := separate c 38 51 rfl x2 (d1_11 c)
  have x4 := bv c 30 29 true x3
  have x5 := output c 29 30 rfl x1 x4
  have x6 := bv c 27 26 true x5
  have x7 := output c 26 27 rfl hyp x6
  have x8 := bv c 20 19 true x7
  have x9 := separate c 6 51 rfl x2 (d1_11 c)
  have x10 := bv c 192 29 true x9
  have x11 := separate c 6 77 rfl x2 (d1_11 c)
  have x12 := bc c 29 192 69 true true x10 x11
  have x13 := bc c 30 29 69 true false x3 x12
  have x14 := output c 30 69 rfl x1 x13
  have x15 := output c 26 63 rfl hyp x14
  have x16 := bc c 19 20 53 true true x8 x15
  have x17 := follow c 27 63 rfl x0 x16
  have x18 := rev c 8 7 x17
  have x19 := chain c 6 7 8 hyp x18
  have x20 := dir c 4 6 rfl rfl x19
  have x21 := rvNot c 1 11 (d1_11 c)
  have x22 := separate c 51 116 rfl x2 x21
  have x23 := separate c 51 66 rfl x2 x21
  have x24 := bv c 29 28 true x23
  have x25 := separate c 51 135 rfl x2 x21
  have x26 := bc c 28 29 17 true true x24 x25
  have x27 := copied c 66 135 rfl x2 x26
  have x28 := refl c 4
  have x29 := dir c 13 161 rfl rfl x28
  have x30 := bv c 7 135 true x29
  have x31 := dir c 13 16 rfl rfl x28
  have x32 := bc c 192 29 30 true true x9 x4
  have x33 := copied c 6 38 rfl x2 x32
  have x34 := refl c 11
  have x35 := rvNot c 5 11 (d5_11 c)
  have x36 := separate c 52 54 rfl x34 x35
  have x37 := bv c 50 48 true x36
  have x38 := output c 48 50 rfl hyp x37
  have x39 := bv c 40 38 true x38
  have x40 := separate c 54 89 rfl x34 (d5_11 c)
  have x41 := separate c 6 101 rfl x2 (d1_11 c)
  have x42 := bc c 29 192 67 true true x10 x41
  have x43 := bc c 30 29 67 true false x3 x42
  have x44 := output c 30 67 rfl x1 x43
  have x45 := output c 26 65 rfl hyp x44
  have x46 := copied c 51 77 rfl x2 x12
  have x47 := bc c 20 51 77 true false x45 x46
  have x48 := bc c 19 20 77 true true x8 x47
  have x49 := copied c 27 87 rfl x0 x48
  have x50 := bv c 27 87 false x49
  have x51 := bc c 27 26 63 true true x5 x14
  have x52 := bc c 87 27 63 false false x50 x51
  have x53 := bc c 48 87 63 true false x40 x52
  have x54 := output c 48 63 rfl hyp x53
  have x55 := bv c 20 53 true x15
  have x56 := bc c 40 53 20 true true x54 x55
  have x57 := bc c 38 40 20 true false x39 x56
  have x58 := bc c 6 38 20 false true x33 x57
  have x59 := bc c 7 6 20 true true x31 x58
  have x60 := bc c 135 7 20 true false x30 x59
  have x61 := bc c 66 135 20 false true x27 x60
  have x62 := bc c 29 66 20 true true x22 x61
  have x63 := bc c 192 29 20 true false x9 x62
  have x64 := bc c 190 192 20 true true x20 x63
  have x65 := refl c 6
  have x66 := refl c 15
  have x67 := separate c 12 24 rfl x66 (d4_12 c)
  have x68 := rvNot c 4 12 (d4_12 c)
  have x69 := separate c 24 145 rfl x66 x68
  have x70 := bv c 66 135 false x27
  have x71 := bv c 29 66 true x22
  have x72 := bc c 66 29 30 true true x71 x4
  have x73 := bc c 135 66 30 false false x70 x72
  have x74 := bc c 7 135 30 true false x29 x73
  have x75 := output c 7 30 rfl x1 x74
  have x76 := bv c 48 87 true x40
  have x77 := separate c 53 54 rfl x34 x35
  have x78 := bv c 49 48 true x77
  have x79 := rev c 6 7 hyp
  have x80 := output c 48 49 rfl hyp x78
  have x81 := bv c 40 39 true x80
  have x82 := separate c 54 78 rfl x34 (d5_11 c)
  have x83 := output c 48 76 rfl hyp x82
  have x84 := refl c 12
  have x85 := dir c 3 56 rfl rfl x84
  have x86 := bv c 1 54 true x85
  have x87 := dir c 3 107 rfl rfl x84
  have x88 := bc c 54 1 105 true true x86 x87
  have x89 := copied c 56 107 rfl x84 x88
  have x90 := copied c 62 111 rfl x65 x89
  have x91 := copied c 70 121 rfl x1 x90
  have x92 := bc c 40 70 121 true false x83 x91
  have x93 := bc c 39 40 121 true true x81 x92
  have x94 := copied c 49 129 rfl x79 x93
  have x95 := bc c 48 49 129 true false x78 x94
  have x96 := bc c 87 48 129 true true x76 x95
  have x97 := bc c 27 87 129 false false x49 x96
  have x98 := bc c 26 27 129 true false x6 x97
  have x99 := bc c 5 26 129 true true x75 x98
  have x100 := copied c 7 141 rfl x1 x99
  have x101 := bv c 7 141 false x100
  have x102 := bc c 141 7 30 false true x101 x74
  have x103 := bc c 22 141 30 true true x69 x102
  have x104 := bc c 8 22 30 true false x67 x103
  have x105 := output c 8 30 rfl x1 x104
  have x106 := output c 4 26 rfl x65 x105
  have x107 := impossible c 190 20 x64 x106
  exact x107

theorem d6_8 : ¬eq c 6 8 := by
  intro hyp
  have x0 := dir c 4 6 rfl rfl hyp
  have x1 := bv c 190 192 true x0
  have x2 := dir c 4 51 rfl rfl hyp
  have x3 := bc c 192 190 29 true true x1 x2
  have x4 := refl c 8
  have x5 := separate c 6 51 rfl x4 (d1_11 c)
  have x6 := impossible c 192 29 x3 x5
  exact x6

theorem d6_9 : ¬eq c 6 9 := by
  intro hyp
  have x0 := dir c 4 17 rfl rfl hyp
  have x1 := bv c 190 203 true x0
  have x2 := refl c 6
  have x3 := rvNot c 6 7 (d6_7 c)
  have x4 := separate c 4 61 rfl x2 x3
  have x5 := bc c 203 190 57 true true x1 x4
  have x6 := rev c 6 9 hyp
  have x7 := dir c 17 61 rfl rfl x6
  have x8 := impossible c 203 57 x5 x7
  exact x8

theorem d6_10 : ¬eq c 6 10 := by
  intro hyp
  have x0 := dir c 4 9 rfl rfl hyp
  have x1 := bv c 190 3 true x0
  have x2 := refl c 6
  have x3 := rvNot c 6 7 (d6_7 c)
  have x4 := separate c 4 61 rfl x2 x3
  have x5 := bc c 3 190 57 true true x1 x4
  have x6 := rev c 6 10 hyp
  have x7 := dir c 9 61 rfl rfl x6
  have x8 := impossible c 3 57 x5 x7
  exact x8

theorem d6_11 : ¬eq c 6 11 := by
  intro hyp
  have x0 := dir c 4 52 rfl rfl hyp
  have x1 := bv c 190 50 true x0
  have x2 := dir c 4 54 rfl rfl hyp
  have x3 := bc c 50 190 48 true true x1 x2
  have x4 := refl c 11
  have x5 := rvNot c 5 11 (d5_11 c)
  have x6 := separate c 52 54 rfl x4 x5
  have x7 := impossible c 50 48 x3 x6
  exact x7

theorem d6_12 : ¬eq c 6 12 := by
  intro hyp
  have x0 := rev c 6 12 hyp
  have x1 := separate c 3 4 rfl x0 (d6_7 c)
  have x2 := bv c 1 190 true x1
  have x3 := refl c 12
  have x4 := dir c 3 56 rfl rfl x3
  have x5 := bc c 190 1 54 true true x2 x4
  have x6 := dir c 4 56 rfl rfl hyp
  have x7 := impossible c 190 54 x5 x6
  exact x7

theorem d6_13 : ¬eq c 6 13 := by
  intro hyp
  have x0 := refl c 6
  have x1 := rvNot c 6 7 (d6_7 c)
  have x2 := separate c 4 61 rfl x0 x1
  have x3 := bv c 190 57 true x2
  have x4 := dir c 4 72 rfl rfl hyp
  have x5 := bc c 57 190 60 true true x3 x4
  have x6 := dir c 61 72 rfl rfl hyp
  have x7 := impossible c 57 60 x5 x6
  exact x7

theorem d6_14 : ¬eq c 6 14 := by
  intro hyp
  have x0 := dir c 4 21 rfl rfl hyp
  have x1 := bv c 190 11 true x0
  have x2 := refl c 6
  have x3 := rvNot c 6 7 (d6_7 c)
  have x4 := separate c 4 61 rfl x2 x3
  have x5 := bc c 11 190 57 true true x1 x4
  have x6 := rev c 6 14 hyp
  have x7 := dir c 21 61 rfl rfl x6
  have x8 := impossible c 11 57 x5 x7
  exact x8

theorem d6_15 : ¬eq c 6 15 := by
  intro hyp
  have x0 := rvNot c 4 7 (d4_7 c)
  have x1 := separate c 4 12 rfl hyp x0
  have x2 := bv c 190 8 true x1
  have x3 := refl c 6
  have x4 := rvNot c 6 7 (d6_7 c)
  have x5 := separate c 4 61 rfl x3 x4
  have x6 := bc c 8 190 57 true true x2 x5
  have x7 := rev c 6 15 hyp
  have x8 := separate c 12 61 rfl x7 (d4_6 c)
  have x9 := impossible c 8 57 x6 x8
  exact x9

theorem d7_8 : ¬eq c 7 8 := by
  intro hyp
  have x0 := dir c 5 6 rfl rfl hyp
  have x1 := bv c 191 192 true x0
  have x2 := dir c 5 66 rfl rfl hyp
  have x3 := refl c 8
  have x4 := dir c 5 28 rfl rfl hyp
  have x5 := bc c 192 191 18 true true x1 x4
  have x6 := copied c 6 28 rfl x3 x5
  have x7 := bv c 6 28 false x6
  have x8 := dir c 5 38 rfl rfl hyp
  have x9 := bc c 192 191 30 true true x1 x8
  have x10 := copied c 6 38 rfl x3 x9
  have x11 := bc c 28 6 38 false false x7 x10
  have x12 := bc c 191 28 38 true false x2 x11
  have x13 := bc c 192 191 38 true true x1 x12
  have x14 := rev c 7 8 hyp
  have x15 := dir c 6 50 rfl rfl x14
  have x16 := impossible c 192 38 x13 x15
  exact x16

theorem d7_9 : ¬eq c 7 9 := by
  intro hyp
  have x0 := dir c 5 17 rfl rfl hyp
  have x1 := bv c 191 203 true x0
  have x2 := refl c 7
  have x3 := rvNot c 7 8 (d7_8 c)
  have x4 := separate c 5 49 rfl x2 x3
  have x5 := bc c 203 191 39 true true x1 x4
  have x6 := rev c 7 9 hyp
  have x7 := dir c 17 49 rfl rfl x6
  have x8 := impossible c 203 39 x5 x7
  exact x8

theorem d7_10 : ¬eq c 7 10 := by
  intro hyp
  have x0 := dir c 5 9 rfl rfl hyp
  have x1 := bv c 191 3 true x0
  have x2 := refl c 7
  have x3 := rvNot c 7 8 (d7_8 c)
  have x4 := separate c 5 49 rfl x2 x3
  have x5 := bc c 3 191 39 true true x1 x4
  have x6 := rev c 7 10 hyp
  have x7 := dir c 9 49 rfl rfl x6
  have x8 := impossible c 3 39 x5 x7
  exact x8

theorem d7_11 : ¬eq c 7 11 := by
  intro hyp
  have x0 := refl c 7
  have x1 := rvNot c 7 8 (d7_8 c)
  have x2 := separate c 5 49 rfl x0 x1
  have x3 := bv c 191 39 true x2
  have x4 := dir c 5 52 rfl rfl hyp
  have x5 := bc c 39 191 50 true true x3 x4
  have x6 := dir c 49 52 rfl rfl hyp
  have x7 := impossible c 39 50 x5 x6
  exact x7

theorem d7_12 : ¬eq c 7 12 := by
  intro hyp
  have x0 := rev c 7 12 hyp
  have x1 := separate c 3 5 rfl x0 (d6_8 c)
  have x2 := bv c 1 191 true x1
  have x3 := separate c 3 49 rfl x0 (d6_7 c)
  have x4 := bc c 191 1 39 true true x2 x3
  have x5 := refl c 7
  have x6 := rvNot c 7 8 (d7_8 c)
  have x7 := separate c 5 49 rfl x5 x6
  have x8 := impossible c 191 39 x4 x7
  exact x8

theorem d7_13 : ¬eq c 7 13 := by
  intro hyp
  have x0 := refl c 7
  have x1 := rvNot c 7 8 (d7_8 c)
  have x2 := separate c 5 49 rfl x0 x1
  have x3 := bv c 191 39 true x2
  have x4 := dir c 5 72 rfl rfl hyp
  have x5 := bc c 39 191 60 true true x3 x4
  have x6 := dir c 49 72 rfl rfl hyp
  have x7 := impossible c 39 60 x5 x6
  exact x7

theorem d7_14 : ¬eq c 7 14 := by
  intro hyp
  have x0 := dir c 5 21 rfl rfl hyp
  have x1 := bv c 191 11 true x0
  have x2 := refl c 7
  have x3 := rvNot c 7 8 (d7_8 c)
  have x4 := separate c 5 49 rfl x2 x3
  have x5 := bc c 11 191 39 true true x1 x4
  have x6 := rev c 7 14 hyp
  have x7 := dir c 21 49 rfl rfl x6
  have x8 := impossible c 11 39 x5 x7
  exact x8

theorem d7_15 : ¬eq c 7 15 := by
  intro hyp
  have x0 := rvNot c 4 8 (d4_8 c)
  have x1 := separate c 5 12 rfl hyp x0
  have x2 := bv c 191 8 true x1
  have x3 := refl c 7
  have x4 := rvNot c 7 8 (d7_8 c)
  have x5 := separate c 5 49 rfl x3 x4
  have x6 := bc c 8 191 39 true true x2 x5
  have x7 := rev c 7 15 hyp
  have x8 := separate c 12 49 rfl x7 (d4_7 c)
  have x9 := impossible c 8 39 x6 x8
  exact x9

theorem d8_9 : ¬eq c 8 9 := by
  intro hyp
  have x0 := rev c 8 9 hyp
  have x1 := separate c 6 20 rfl hyp (d1_14 c)
  have x2 := bv c 192 14 true x1
  have x3 := refl c 8
  have x4 := separate c 6 51 rfl x3 (d1_11 c)
  have x5 := bc c 14 192 29 true true x2 x4
  have x6 := follow c 20 51 rfl x0 x5
  have x7 := dir c 11 52 rfl rfl x6
  have x8 := refl c 11
  have x9 := rvNot c 5 11 (d5_11 c)
  have x10 := separate c 52 54 rfl x8 x9
  have x11 := bc c 9 50 48 true true x7 x10
  have x12 := dir c 11 54 rfl rfl x6
  have x13 := impossible c 9 48 x11 x12
  exact x13

theorem d8_10 : ¬eq c 8 10 := by
  intro hyp
  have x0 := separate c 6 9 rfl hyp (d1_3 c)
  have x1 := bv c 192 3 true x0
  have x2 := refl c 8
  have x3 := separate c 6 51 rfl x2 (d1_11 c)
  have x4 := bc c 3 192 29 true true x1 x3
  have x5 := rev c 8 10 hyp
  have x6 := separate c 9 51 rfl x5 (d3_11 c)
  have x7 := impossible c 3 29 x4 x6
  exact x7

theorem d8_11 : ¬eq c 8 11 := by
  intro hyp
  have x0 := refl c 8
  have x1 := separate c 6 51 rfl x0 (d1_11 c)
  have x2 := bv c 192 29 true x1
  have x3 := separate c 6 52 rfl hyp (d1_11 c)
  have x4 := bc c 29 192 50 true true x2 x3
  have x5 := refl c 7
  have x6 := separate c 49 65 rfl x5 (d7_8 c)
  have x7 := bv c 39 51 true x6
  have x8 := rvNot c 7 8 (d7_8 c)
  have x9 := separate c 5 49 rfl x5 x8
  have x10 := bv c 191 39 true x9
  have x11 := separate c 5 64 rfl x5 x8
  have x12 := bc c 39 191 52 true true x10 x11
  have x13 := bc c 51 39 52 true false x7 x12
  have x14 := output c 51 52 rfl hyp x13
  have x15 := impossible c 29 50 x4 x14
  exact x15

theorem d8_12 : ¬eq c 8 12 := by
  intro hyp
  have x0 := rev c 8 12 hyp
  have x1 := dir c 3 6 rfl rfl x0
  have x2 := bv c 1 192 true x1
  have x3 := dir c 3 51 rfl rfl x0
  have x4 := bc c 192 1 29 true true x2 x3
  have x5 := refl c 8
  have x6 := separate c 6 51 rfl x5 (d1_11 c)
  have x7 := impossible c 192 29 x4 x6
  exact x7

theorem d8_13 : ¬eq c 8 13 := by
  intro hyp
  have x0 := refl c 8
  have x1 := separate c 6 51 rfl x0 (d1_11 c)
  have x2 := bv c 192 29 true x1
  have x3 := separate c 6 72 rfl hyp (d1_2 c)
  have x4 := bc c 29 192 60 true true x2 x3
  have x5 := rvNot c 2 11 (d2_11 c)
  have x6 := separate c 51 72 rfl hyp x5
  have x7 := impossible c 29 60 x4 x6
  exact x7

theorem d8_14 : ¬eq c 8 14 := by
  intro hyp
  have x0 := dir c 6 11 rfl rfl hyp
  have x1 := bv c 192 9 true x0
  have x2 := separate c 6 21 rfl hyp (d1_14 c)
  have x3 := bc c 9 192 11 true true x1 x2
  have x4 := refl c 14
  have x5 := dir c 11 21 rfl rfl x4
  have x6 := impossible c 9 11 x3 x5
  exact x6

theorem d8_15 : ¬eq c 8 15 := by
  intro hyp
  have x0 := dir c 6 12 rfl rfl hyp
  have x1 := bv c 192 8 true x0
  have x2 := dir c 6 24 rfl rfl hyp
  have x3 := bc c 8 192 22 true true x1 x2
  have x4 := refl c 15
  have x5 := separate c 12 24 rfl x4 (d4_12 c)
  have x6 := impossible c 8 22 x3 x5
  exact x6

theorem d9_10 : ¬eq c 9 10 := by
  intro hyp
  have x0 := refl c 14
  have x1 := dir c 21 23 rfl rfl x0
  have x2 := bv c 11 209 true x1
  have x3 := dir c 21 159 rfl rfl x0
  have x4 := bc c 209 11 157 true true x2 x3
  have x5 := dir c 21 144 rfl rfl x0
  have x6 := bc c 209 11 142 true true x2 x5
  have x7 := copied c 23 144 rfl x0 x6
  have x8 := dir c 11 170 rfl rfl x0
  have x9 := bv c 9 144 true x8
  have x10 := dir c 11 21 rfl rfl x0
  have x11 := refl c 10
  have x12 := rvNot c 3 9 (d3_9 c)
  have x13 := separate c 17 31 rfl hyp x12
  have x14 := bv c 203 25 true x13
  have x15 := separate c 17 41 rfl hyp x12
  have x16 := refl c 0
  have x17 := separate c 0 35 rfl x16 (d5_6 c)
  have x18 := bv c 186 33 true x17
  have x19 := separate c 0 74 rfl x16 (d5_6 c)
  have x20 := bc c 33 186 72 true true x18 x19
  have x21 := copied c 35 74 rfl x16 x20
  have x22 := refl c 5
  have x23 := dir c 1 80 rfl rfl x22
  have x24 := bv c 187 74 true x23
  have x25 := dir c 1 55 rfl rfl x22
  have x26 := refl c 12
  have x27 := dir c 2 45 rfl rfl x22
  have x28 := bv c 0 41 true x27
  have x29 := dir c 2 126 rfl rfl x22
  have x30 := bc c 41 0 122 true true x28 x29
  have x31 := copied c 45 126 rfl x22 x30
  have x32 := copied c 47 128 rfl x26 x31
  have x33 := bc c 187 47 128 true false x25 x32
  have x34 := bc c 74 187 128 true true x24 x33
  have x35 := bc c 35 74 128 false false x21 x34
  have x36 := bc c 203 35 128 true false x15 x35
  have x37 := bc c 25 203 128 true true x14 x36
  have x38 := copied c 31 142 rfl x11 x37
  have x39 := bv c 31 142 false x38
  have x40 := bc c 25 203 35 true true x14 x15
  have x41 := copied c 31 41 rfl x11 x40
  have x42 := dir c 1 2 rfl rfl x22
  have x43 := bv c 187 0 true x42
  have x44 := bv c 35 74 false x21
  have x45 := bv c 203 35 true x15
  have x46 := rev c 9 10 hyp
  have x47 := separate c 9 17 rfl x46 (d3_9 c)
  have x48 := bv c 3 203 true x47
  have x49 := separate c 9 165 rfl x46 (d3_14 c)
  have x50 := bc c 203 3 159 true true x48 x49
  have x51 := bc c 35 203 159 true false x45 x50
  have x52 := bc c 74 35 159 false true x44 x51
  have x53 := bc c 187 74 159 true true x23 x52
  have x54 := bc c 0 187 159 true false x43 x53
  have x55 := bc c 41 0 159 true true x28 x54
  have x56 := bc c 31 41 159 false false x41 x55
  have x57 := bc c 142 31 159 false false x39 x56
  have x58 := bc c 11 142 159 true false x5 x57
  have x59 := bc c 9 11 159 true true x10 x58
  have x60 := bc c 144 9 159 true false x9 x59
  have x61 := bc c 23 144 159 false true x7 x60
  have x62 := output c 23 159 rfl x0 x61
  have x63 := impossible c 209 157 x4 x62
  exact x63

theorem d9_11 : ¬eq c 9 11 := by
  intro hyp
  have x0 := refl c 8
  have x1 := rvNot c 1 11 (d1_11 c)
  have x2 := separate c 51 135 rfl x0 x1
  have x3 := bv c 29 17 true x2
  have x4 := separate c 51 116 rfl x0 x1
  have x5 := separate c 51 66 rfl x0 x1
  have x6 := bv c 29 28 true x5
  have x7 := bc c 28 29 66 true true x6 x4
  have x8 := copied c 66 116 rfl x0 x7
  have x9 := refl c 7
  have x10 := separate c 49 134 rfl x9 (d7_8 c)
  have x11 := bv c 39 116 true x10
  have x12 := rvNot c 7 8 (d7_8 c)
  have x13 := separate c 5 49 rfl x9 x12
  have x14 := bv c 191 39 true x13
  have x15 := separate c 5 64 rfl x9 x12
  have x16 := bc c 39 191 52 true true x14 x15
  have x17 := bc c 116 39 52 true false x11 x16
  have x18 := bc c 66 116 52 false true x8 x17
  have x19 := bc c 29 66 52 true true x4 x18
  have x20 := bc c 17 29 52 true false x3 x19
  have x21 := output c 17 52 rfl hyp x20
  have x22 := separate c 49 50 rfl x9 (d7_8 c)
  have x23 := bv c 39 38 true x22
  have x24 := separate c 49 65 rfl x9 (d7_8 c)
  have x25 := bc c 38 39 51 true true x23 x24
  have x26 := copied c 50 65 rfl x9 x25
  have x27 := refl c 1
  have x28 := separate c 38 51 rfl x0 (d1_11 c)
  have x29 := separate c 6 51 rfl x0 (d1_11 c)
  have x30 := bv c 192 29 true x29
  have x31 := separate c 6 101 rfl x0 (d1_11 c)
  have x32 := bc c 29 192 67 true true x30 x31
  have x33 := bc c 30 29 67 true false x28 x32
  have x34 := output c 30 67 rfl x27 x33
  have x35 := bv c 26 65 true x34
  have x36 := bv c 30 29 true x28
  have x37 := output c 29 30 rfl x27 x36
  have x38 := bv c 27 26 true x37
  have x39 := separate c 49 76 rfl x9 (d7_8 c)
  have x40 := bc c 116 39 70 true true x11 x39
  have x41 := bc c 66 116 70 false false x8 x40
  have x42 := bc c 29 66 70 true false x4 x41
  have x43 := output c 29 70 rfl x27 x42
  have x44 := refl c 6
  have x45 := separate c 61 62 rfl x44 (d6_7 c)
  have x46 := bv c 57 56 true x45
  have x47 := separate c 61 75 rfl x44 (d6_7 c)
  have x48 := bc c 56 57 71 true true x46 x47
  have x49 := copied c 62 75 rfl x44 x48
  have x50 := bc c 27 62 75 true false x43 x49
  have x51 := bc c 26 27 75 true true x38 x50
  have x52 := bc c 65 26 75 true false x35 x51
  have x53 := bc c 50 65 75 false true x26 x52
  have x54 := bc c 203 50 75 true true x21 x53
  have x55 := rvNot c 5 9 (d5_9 c)
  have x56 := separate c 17 79 rfl hyp x55
  have x57 := impossible c 203 75 x54 x56
  exact x57

theorem d9_12 : ¬eq c 9 12 := by
  intro hyp
  have x0 := rev c 9 12 hyp
  have x1 := dir c 3 17 rfl rfl x0
  have x2 := bv c 1 203 true x1
  have x3 := refl c 12
  have x4 := dir c 3 56 rfl rfl x3
  have x5 := bc c 203 1 54 true true x2 x4
  have x6 := rvNot c 2 9 (d2_9 c)
  have x7 := separate c 17 56 rfl hyp x6
  have x8 := impossible c 203 54 x5 x7
  exact x8

theorem d9_13 : ¬eq c 9 13 := by
  intro hyp
  have x0 := refl c 0
  have x1 := separate c 0 35 rfl x0 (d5_6 c)
  have x2 := bv c 186 33 true x1
  have x3 := separate c 0 60 rfl x0 (d5_6 c)
  have x4 := bc c 33 186 58 true true x2 x3
  have x5 := copied c 35 60 rfl x0 x4
  have x6 := bv c 35 60 false x5
  have x7 := separate c 0 74 rfl x0 (d5_6 c)
  have x8 := bc c 33 186 72 true true x2 x7
  have x9 := copied c 35 74 rfl x0 x8
  have x10 := refl c 5
  have x11 := dir c 1 80 rfl rfl x10
  have x12 := bv c 187 74 true x11
  have x13 := dir c 1 2 rfl rfl x10
  have x14 := dir c 2 45 rfl rfl x10
  have x15 := refl c 10
  have x16 := dir c 1 55 rfl rfl x10
  have x17 := refl c 12
  have x18 := bv c 0 41 true x14
  have x19 := dir c 2 126 rfl rfl x10
  have x20 := bc c 41 0 122 true true x18 x19
  have x21 := copied c 45 126 rfl x10 x20
  have x22 := copied c 47 128 rfl x17 x21
  have x23 := bc c 187 47 128 true false x16 x22
  have x24 := bc c 74 187 128 true true x12 x23
  have x25 := bc c 35 74 128 false false x9 x24
  have x26 := copied c 41 142 rfl x15 x25
  have x27 := refl c 14
  have x28 := dir c 21 144 rfl rfl x27
  have x29 := bv c 11 142 true x28
  have x30 := dir c 11 21 rfl rfl x27
  have x31 := bv c 9 11 true x30
  have x32 := dir c 11 170 rfl rfl x27
  have x33 := dir c 21 23 rfl rfl x27
  have x34 := bv c 11 209 true x33
  have x35 := bc c 209 11 142 true true x34 x28
  have x36 := copied c 23 144 rfl x27 x35
  have x37 := bv c 23 144 false x36
  have x38 := dir c 21 159 rfl rfl x27
  have x39 := bc c 209 11 157 true true x34 x38
  have x40 := copied c 23 159 rfl x27 x39
  have x41 := bc c 144 23 159 false false x37 x40
  have x42 := bc c 9 144 159 true false x32 x41
  have x43 := bc c 11 9 159 true true x31 x42
  have x44 := bc c 142 11 159 true false x29 x43
  have x45 := bc c 41 142 159 false true x26 x44
  have x46 := bc c 0 41 159 true true x14 x45
  have x47 := bc c 187 0 159 true false x13 x46
  have x48 := bc c 74 187 159 true true x12 x47
  have x49 := bc c 35 74 159 false false x9 x48
  have x50 := bc c 60 35 159 false false x6 x49
  have x51 := rev c 9 13 hyp
  have x52 := separate c 72 165 rfl x51 (d2_14 c)
  have x53 := impossible c 60 159 x50 x52
  exact x53

theorem d9_14 : ¬eq c 9 14 := by
  intro hyp
  have x0 := rev c 9 14 hyp
  have x1 := dir c 11 17 rfl rfl x0
  have x2 := bv c 9 203 true x1
  have x3 := refl c 14
  have x4 := dir c 11 166 rfl rfl x3
  have x5 := bc c 203 9 156 true true x2 x4
  have x6 := refl c 8
  have x7 := rvNot c 1 11 (d1_11 c)
  have x8 := separate c 51 135 rfl x6 x7
  have x9 := bv c 29 17 true x8
  have x10 := separate c 38 51 rfl x6 (d1_11 c)
  have x11 := bv c 30 29 true x10
  have x12 := refl c 1
  have x13 := output c 29 30 rfl x12 x11
  have x14 := bv c 27 26 true x13
  have x15 := separate c 51 116 rfl x6 x7
  have x16 := separate c 51 66 rfl x6 x7
  have x17 := bv c 29 28 true x16
  have x18 := bc c 28 29 66 true true x17 x15
  have x19 := copied c 66 116 rfl x6 x18
  have x20 := refl c 7
  have x21 := separate c 49 134 rfl x20 (d7_8 c)
  have x22 := bv c 39 116 true x21
  have x23 := separate c 49 76 rfl x20 (d7_8 c)
  have x24 := bc c 116 39 70 true true x22 x23
  have x25 := bc c 66 116 70 false false x19 x24
  have x26 := bc c 29 66 70 true false x15 x25
  have x27 := output c 29 70 rfl x12 x26
  have x28 := refl c 6
  have x29 := refl c 12
  have x30 := dir c 3 56 rfl rfl x29
  have x31 := bv c 1 54 true x30
  have x32 := dir c 3 107 rfl rfl x29
  have x33 := bc c 54 1 105 true true x31 x32
  have x34 := copied c 56 107 rfl x29 x33
  have x35 := copied c 62 111 rfl x28 x34
  have x36 := bc c 27 62 111 true false x27 x35
  have x37 := bc c 26 27 111 true true x14 x36
  have x38 := copied c 30 121 rfl x12 x37
  have x39 := separate c 61 129 rfl x28 (d6_7 c)
  have x40 := bv c 57 121 true x39
  have x41 := rvNot c 6 7 (d6_7 c)
  have x42 := separate c 4 61 rfl x28 x41
  have x43 := bv c 190 57 true x42
  have x44 := separate c 4 178 rfl x28 x41
  have x45 := bc c 57 190 166 true true x43 x44
  have x46 := bc c 121 57 166 true false x40 x45
  have x47 := bc c 30 121 166 false true x38 x46
  have x48 := bc c 29 30 166 true true x11 x47
  have x49 := bc c 17 29 166 true false x9 x48
  have x50 := output c 17 166 rfl hyp x49
  have x51 := impossible c 203 156 x5 x50
  exact x51

theorem d9_15 : ¬eq c 9 15 := by
  intro hyp
  have x0 := rev c 9 15 hyp
  have x1 := dir c 15 17 rfl rfl x0
  have x2 := dir c 12 17 rfl rfl x0
  have x3 := bv c 8 203 true x2
  have x4 := refl c 15
  have x5 := separate c 12 24 rfl x4 (d4_12 c)
  have x6 := refl c 14
  have x7 := dir c 11 21 rfl rfl x6
  have x8 := bv c 9 11 true x7
  have x9 := dir c 11 22 rfl rfl x6
  have x10 := bc c 11 9 10 true true x8 x9
  have x11 := copied c 21 22 rfl x6 x10
  have x12 := bv c 21 22 false x11
  have x13 := dir c 11 166 rfl rfl x6
  have x14 := bc c 11 9 156 true true x8 x13
  have x15 := copied c 21 166 rfl x6 x14
  have x16 := refl c 6
  have x17 := rvNot c 6 7 (d6_7 c)
  have x18 := separate c 4 178 rfl x16 x17
  have x19 := bv c 190 166 true x18
  have x20 := separate c 4 61 rfl x16 x17
  have x21 := separate c 61 129 rfl x16 (d6_7 c)
  have x22 := refl c 1
  have x23 := refl c 8
  have x24 := separate c 38 51 rfl x23 (d1_11 c)
  have x25 := bv c 30 29 true x24
  have x26 := output c 29 30 rfl x22 x25
  have x27 := bv c 27 26 true x26
  have x28 := rvNot c 1 11 (d1_11 c)
  have x29 := separate c 51 116 rfl x23 x28
  have x30 := separate c 51 66 rfl x23 x28
  have x31 := bv c 29 28 true x30
  have x32 := bc c 28 29 66 true true x31 x29
  have x33 := copied c 66 116 rfl x23 x32
  have x34 := refl c 7
  have x35 := separate c 49 134 rfl x34 (d7_8 c)
  have x36 := bv c 39 116 true x35
  have x37 := separate c 49 76 rfl x34 (d7_8 c)
  have x38 := bc c 116 39 70 true true x36 x37
  have x39 := bc c 66 116 70 false false x33 x38
  have x40 := bc c 29 66 70 true false x29 x39
  have x41 := output c 29 70 rfl x22 x40
  have x42 := refl c 12
  have x43 := dir c 3 56 rfl rfl x42
  have x44 := bv c 1 54 true x43
  have x45 := dir c 3 107 rfl rfl x42
  have x46 := bc c 54 1 105 true true x44 x45
  have x47 := copied c 56 107 rfl x42 x46
  have x48 := copied c 62 111 rfl x16 x47
  have x49 := bc c 27 62 111 true false x41 x48
  have x50 := bc c 26 27 111 true true x27 x49
  have x51 := copied c 30 121 rfl x22 x50
  have x52 := bv c 30 121 false x51
  have x53 := separate c 61 62 rfl x16 (d6_7 c)
  have x54 := bv c 57 56 true x53
  have x55 := bc c 56 57 121 true true x54 x21
  have x56 := copied c 62 129 rfl x16 x55
  have x57 := bc c 27 62 129 true false x41 x56
  have x58 := bc c 26 27 129 true true x27 x57
  have x59 := copied c 30 141 rfl x22 x58
  have x60 := bc c 121 30 141 false false x52 x59
  have x61 := bc c 57 121 141 true false x21 x60
  have x62 := bc c 190 57 141 true true x20 x61
  have x63 := bc c 166 190 141 true false x19 x62
  have x64 := bc c 21 166 141 false true x15 x63
  have x65 := bc c 22 21 141 false true x12 x64
  have x66 := bc c 8 22 141 true true x5 x65
  have x67 := bc c 203 8 141 true false x3 x66
  have x68 := bc c 13 203 141 true true x1 x67
  have x69 := dir c 12 19 rfl rfl x0
  have x70 := bv c 8 15 true x69
  have x71 := dir c 12 165 rfl rfl x0
  have x72 := dir c 21 23 rfl rfl x6
  have x73 := bv c 11 209 true x72
  have x74 := dir c 21 159 rfl rfl x6
  have x75 := bc c 209 11 157 true true x73 x74
  have x76 := copied c 23 159 rfl x6 x75
  have x77 := bv c 23 159 false x76
  have x78 := dir c 21 144 rfl rfl x6
  have x79 := bc c 209 11 142 true true x73 x78
  have x80 := copied c 23 144 rfl x6 x79
  have x81 := dir c 11 170 rfl rfl x6
  have x82 := bv c 9 144 true x81
  have x83 := dir c 21 147 rfl rfl x6
  have x84 := bc c 9 11 145 true true x7 x83
  have x85 := bc c 144 9 145 true false x82 x84
  have x86 := bc c 23 144 145 false true x80 x85
  have x87 := bc c 159 23 145 false true x77 x86
  have x88 := bc c 8 159 145 true true x71 x87
  have x89 := bc c 15 8 145 true false x70 x88
  have x90 := output c 15 145 rfl x4 x89
  have x91 := impossible c 13 141 x68 x90
  exact x91

theorem d10_11 : ¬eq c 10 11 := by
  intro hyp
  have x0 := separate c 9 52 rfl hyp (d3_11 c)
  have x1 := refl c 7
  have x2 := separate c 49 50 rfl x1 (d7_8 c)
  have x3 := bv c 39 38 true x2
  have x4 := separate c 49 65 rfl x1 (d7_8 c)
  have x5 := bc c 38 39 51 true true x3 x4
  have x6 := copied c 50 65 rfl x1 x5
  have x7 := refl c 1
  have x8 := refl c 8
  have x9 := separate c 38 51 rfl x8 (d1_11 c)
  have x10 := separate c 6 51 rfl x8 (d1_11 c)
  have x11 := bv c 192 29 true x10
  have x12 := separate c 6 101 rfl x8 (d1_11 c)
  have x13 := bc c 29 192 67 true true x11 x12
  have x14 := bc c 30 29 67 true false x9 x13
  have x15 := output c 30 67 rfl x7 x14
  have x16 := bv c 26 65 true x15
  have x17 := bv c 30 29 true x9
  have x18 := output c 29 30 rfl x7 x17
  have x19 := bv c 27 26 true x18
  have x20 := rvNot c 1 11 (d1_11 c)
  have x21 := separate c 51 116 rfl x8 x20
  have x22 := separate c 51 66 rfl x8 x20
  have x23 := bv c 29 28 true x22
  have x24 := bc c 28 29 66 true true x23 x21
  have x25 := copied c 66 116 rfl x8 x24
  have x26 := separate c 49 134 rfl x1 (d7_8 c)
  have x27 := bv c 39 116 true x26
  have x28 := separate c 49 76 rfl x1 (d7_8 c)
  have x29 := bc c 116 39 70 true true x27 x28
  have x30 := bc c 66 116 70 false false x25 x29
  have x31 := bc c 29 66 70 true false x21 x30
  have x32 := output c 29 70 rfl x7 x31
  have x33 := refl c 6
  have x34 := separate c 61 62 rfl x33 (d6_7 c)
  have x35 := bv c 57 56 true x34
  have x36 := separate c 61 75 rfl x33 (d6_7 c)
  have x37 := bc c 56 57 71 true true x35 x36
  have x38 := copied c 62 75 rfl x33 x37
  have x39 := bc c 27 62 75 true false x32 x38
  have x40 := bc c 26 27 75 true true x19 x39
  have x41 := bc c 65 26 75 true false x16 x40
  have x42 := bc c 50 65 75 false true x6 x41
  have x43 := bc c 3 50 75 true true x0 x42
  have x44 := separate c 9 79 rfl hyp (d3_5 c)
  have x45 := impossible c 3 75 x43 x44
  exact x45

theorem d10_12 : ¬eq c 10 12 := by
  intro hyp
  have x0 := rev c 10 12 hyp
  have x1 := dir c 3 9 rfl rfl x0
  have x2 := bv c 1 3 true x1
  have x3 := refl c 12
  have x4 := dir c 3 56 rfl rfl x3
  have x5 := bc c 3 1 54 true true x2 x4
  have x6 := rvNot c 2 3 (d2_3 c)
  have x7 := separate c 9 56 rfl hyp x6
  have x8 := impossible c 3 54 x5 x7
  exact x8

theorem d10_13 : ¬eq c 10 13 := by
  intro hyp
  have x0 := refl c 0
  have x1 := separate c 0 35 rfl x0 (d5_6 c)
  have x2 := bv c 186 33 true x1
  have x3 := separate c 0 60 rfl x0 (d5_6 c)
  have x4 := bc c 33 186 58 true true x2 x3
  have x5 := copied c 35 60 rfl x0 x4
  have x6 := rvNot c 2 3 (d2_3 c)
  have x7 := separate c 9 72 rfl hyp x6
  have x8 := bv c 3 60 true x7
  have x9 := refl c 10
  have x10 := separate c 9 71 rfl x9 (d3_13 c)
  have x11 := bc c 60 3 61 true true x8 x10
  have x12 := bc c 35 60 61 false false x5 x11
  have x13 := separate c 41 71 rfl x9 (d3_13 c)
  have x14 := impossible c 35 61 x12 x13
  exact x14

theorem d10_14 : ¬eq c 10 14 := by
  intro hyp
  have x0 := dir c 9 11 rfl rfl hyp
  have x1 := bv c 3 9 true x0
  have x2 := separate c 9 21 rfl hyp (d3_14 c)
  have x3 := bc c 9 3 11 true true x1 x2
  have x4 := refl c 14
  have x5 := dir c 11 21 rfl rfl x4
  have x6 := impossible c 9 11 x3 x5
  exact x6

theorem d10_15 : ¬eq c 10 15 := by
  intro hyp
  have x0 := dir c 9 12 rfl rfl hyp
  have x1 := bv c 3 8 true x0
  have x2 := dir c 9 24 rfl rfl hyp
  have x3 := bc c 8 3 22 true true x1 x2
  have x4 := refl c 15
  have x5 := separate c 12 24 rfl x4 (d4_12 c)
  have x6 := impossible c 8 22 x3 x5
  exact x6

theorem d11_12 : ¬eq c 11 12 := by
  intro hyp
  have x0 := rev c 11 12 hyp
  have x1 := dir c 3 52 rfl rfl x0
  have x2 := bv c 1 50 true x1
  have x3 := dir c 3 54 rfl rfl x0
  have x4 := bc c 50 1 48 true true x2 x3
  have x5 := refl c 11
  have x6 := rvNot c 5 11 (d5_11 c)
  have x7 := separate c 52 54 rfl x5 x6
  have x8 := impossible c 50 48 x4 x7
  exact x8

theorem d11_13 : ¬eq c 11 13 := by
  intro hyp
  have x0 := refl c 11
  have x1 := rvNot c 5 11 (d5_11 c)
  have x2 := separate c 52 54 rfl x0 x1
  have x3 := bv c 50 48 true x2
  have x4 := rvNot c 2 11 (d2_11 c)
  have x5 := separate c 52 72 rfl hyp x4
  have x6 := bc c 48 50 60 true true x3 x5
  have x7 := rvNot c 2 5 (d2_5 c)
  have x8 := separate c 54 72 rfl hyp x7
  have x9 := impossible c 48 60 x6 x8
  exact x9

theorem d11_14 : ¬eq c 11 14 := by
  intro hyp
  have x0 := rev c 11 14 hyp
  have x1 := dir c 11 52 rfl rfl x0
  have x2 := refl c 7
  have x3 := separate c 49 50 rfl x2 (d7_8 c)
  have x4 := bv c 39 38 true x3
  have x5 := separate c 49 65 rfl x2 (d7_8 c)
  have x6 := bc c 38 39 51 true true x4 x5
  have x7 := copied c 50 65 rfl x2 x6
  have x8 := refl c 1
  have x9 := refl c 8
  have x10 := separate c 38 51 rfl x9 (d1_11 c)
  have x11 := separate c 6 51 rfl x9 (d1_11 c)
  have x12 := bv c 192 29 true x11
  have x13 := separate c 6 101 rfl x9 (d1_11 c)
  have x14 := bc c 29 192 67 true true x12 x13
  have x15 := bc c 30 29 67 true false x10 x14
  have x16 := output c 30 67 rfl x8 x15
  have x17 := bv c 26 65 true x16
  have x18 := bv c 30 29 true x10
  have x19 := output c 29 30 rfl x8 x18
  have x20 := bv c 27 26 true x19
  have x21 := rvNot c 1 11 (d1_11 c)
  have x22 := separate c 51 116 rfl x9 x21
  have x23 := separate c 51 66 rfl x9 x21
  have x24 := bv c 29 28 true x23
  have x25 := bc c 28 29 66 true true x24 x22
  have x26 := copied c 66 116 rfl x9 x25
  have x27 := separate c 49 134 rfl x2 (d7_8 c)
  have x28 := bv c 39 116 true x27
  have x29 := separate c 49 76 rfl x2 (d7_8 c)
  have x30 := bc c 116 39 70 true true x28 x29
  have x31 := bc c 66 116 70 false false x26 x30
  have x32 := bc c 29 66 70 true false x22 x31
  have x33 := output c 29 70 rfl x8 x32
  have x34 := refl c 6
  have x35 := separate c 61 62 rfl x34 (d6_7 c)
  have x36 := bv c 57 56 true x35
  have x37 := separate c 61 75 rfl x34 (d6_7 c)
  have x38 := bc c 56 57 71 true true x36 x37
  have x39 := copied c 62 75 rfl x34 x38
  have x40 := bc c 27 62 75 true false x33 x39
  have x41 := bc c 26 27 75 true true x20 x40
  have x42 := bc c 65 26 75 true false x17 x41
  have x43 := bc c 50 65 75 false true x7 x42
  have x44 := bc c 9 50 75 true true x1 x43
  have x45 := dir c 11 79 rfl rfl x0
  have x46 := impossible c 9 75 x44 x45
  exact x46

theorem d11_15 : ¬eq c 11 15 := by
  intro hyp
  have x0 := rev c 11 15 hyp
  have x1 := dir c 12 52 rfl rfl x0
  have x2 := refl c 7
  have x3 := separate c 49 50 rfl x2 (d7_8 c)
  have x4 := bv c 39 38 true x3
  have x5 := separate c 49 65 rfl x2 (d7_8 c)
  have x6 := bc c 38 39 51 true true x4 x5
  have x7 := copied c 50 65 rfl x2 x6
  have x8 := refl c 1
  have x9 := refl c 8
  have x10 := separate c 38 51 rfl x9 (d1_11 c)
  have x11 := separate c 6 51 rfl x9 (d1_11 c)
  have x12 := bv c 192 29 true x11
  have x13 := separate c 6 101 rfl x9 (d1_11 c)
  have x14 := bc c 29 192 67 true true x12 x13
  have x15 := bc c 30 29 67 true false x10 x14
  have x16 := output c 30 67 rfl x8 x15
  have x17 := bv c 26 65 true x16
  have x18 := bv c 30 29 true x10
  have x19 := output c 29 30 rfl x8 x18
  have x20 := bv c 27 26 true x19
  have x21 := rvNot c 1 11 (d1_11 c)
  have x22 := separate c 51 116 rfl x9 x21
  have x23 := separate c 51 66 rfl x9 x21
  have x24 := bv c 29 28 true x23
  have x25 := bc c 28 29 66 true true x24 x22
  have x26 := copied c 66 116 rfl x9 x25
  have x27 := separate c 49 134 rfl x2 (d7_8 c)
  have x28 := bv c 39 116 true x27
  have x29 := separate c 49 76 rfl x2 (d7_8 c)
  have x30 := bc c 116 39 70 true true x28 x29
  have x31 := bc c 66 116 70 false false x26 x30
  have x32 := bc c 29 66 70 true false x22 x31
  have x33 := output c 29 70 rfl x8 x32
  have x34 := refl c 6
  have x35 := separate c 61 62 rfl x34 (d6_7 c)
  have x36 := bv c 57 56 true x35
  have x37 := separate c 61 75 rfl x34 (d6_7 c)
  have x38 := bc c 56 57 71 true true x36 x37
  have x39 := copied c 62 75 rfl x34 x38
  have x40 := bc c 27 62 75 true false x33 x39
  have x41 := bc c 26 27 75 true true x20 x40
  have x42 := bc c 65 26 75 true false x17 x41
  have x43 := bc c 50 65 75 false true x7 x42
  have x44 := bc c 8 50 75 true true x1 x43
  have x45 := dir c 12 79 rfl rfl x0
  have x46 := impossible c 8 75 x44 x45
  exact x46

theorem d12_13 : ¬eq c 12 13 := by
  intro hyp
  have x0 := refl c 12
  have x1 := dir c 3 56 rfl rfl x0
  have x2 := bv c 1 54 true x1
  have x3 := dir c 3 185 rfl rfl hyp
  have x4 := bc c 54 1 177 true true x2 x3
  have x5 := separate c 56 185 rfl hyp (d2_13 c)
  have x6 := impossible c 54 177 x4 x5
  exact x6

theorem d12_14 : ¬eq c 12 14 := by
  intro hyp
  have x0 := separate c 3 11 rfl hyp (d6_15 c)
  have x1 := bv c 1 9 true x0
  have x2 := dir c 3 21 rfl rfl hyp
  have x3 := bc c 9 1 11 true true x1 x2
  have x4 := refl c 14
  have x5 := dir c 11 21 rfl rfl x4
  have x6 := impossible c 9 11 x3 x5
  exact x6

theorem d12_15 : ¬eq c 12 15 := by
  intro hyp
  have x0 := rvNot c 4 6 (d4_6 c)
  have x1 := separate c 3 12 rfl hyp x0
  have x2 := bv c 1 8 true x1
  have x3 := separate c 3 24 rfl hyp (d6_12 c)
  have x4 := bc c 8 1 22 true true x2 x3
  have x5 := refl c 15
  have x6 := separate c 12 24 rfl x5 (d4_12 c)
  have x7 := impossible c 8 22 x4 x6
  exact x7

theorem d13_14 : ¬eq c 13 14 := by
  intro hyp
  have x0 := rev c 13 14 hyp
  have x1 := dir c 11 72 rfl rfl x0
  have x2 := refl c 0
  have x3 := separate c 0 35 rfl x2 (d5_6 c)
  have x4 := bv c 186 33 true x3
  have x5 := separate c 0 60 rfl x2 (d5_6 c)
  have x6 := bc c 33 186 58 true true x4 x5
  have x7 := copied c 35 60 rfl x2 x6
  have x8 := bv c 35 60 false x7
  have x9 := refl c 10
  have x10 := separate c 41 71 rfl x9 (d3_13 c)
  have x11 := refl c 6
  have x12 := rvNot c 6 7 (d6_7 c)
  have x13 := separate c 4 61 rfl x11 x12
  have x14 := bv c 190 57 true x13
  have x15 := separate c 4 177 rfl x11 x12
  have x16 := bc c 57 190 167 true true x14 x15
  have x17 := copied c 61 177 rfl x11 x16
  have x18 := bc c 35 61 177 true false x10 x17
  have x19 := bc c 60 35 177 false true x8 x18
  have x20 := bc c 9 60 177 true true x1 x19
  have x21 := dir c 11 185 rfl rfl x0
  have x22 := impossible c 9 177 x20 x21
  exact x22

theorem d13_15 : ¬eq c 13 15 := by
  intro hyp
  have x0 := rev c 13 15 hyp
  have x1 := dir c 12 72 rfl rfl x0
  have x2 := refl c 0
  have x3 := separate c 0 35 rfl x2 (d5_6 c)
  have x4 := bv c 186 33 true x3
  have x5 := separate c 0 60 rfl x2 (d5_6 c)
  have x6 := bc c 33 186 58 true true x4 x5
  have x7 := copied c 35 60 rfl x2 x6
  have x8 := bv c 35 60 false x7
  have x9 := refl c 10
  have x10 := separate c 41 71 rfl x9 (d3_13 c)
  have x11 := refl c 6
  have x12 := rvNot c 6 7 (d6_7 c)
  have x13 := separate c 4 61 rfl x11 x12
  have x14 := bv c 190 57 true x13
  have x15 := separate c 4 177 rfl x11 x12
  have x16 := bc c 57 190 167 true true x14 x15
  have x17 := copied c 61 177 rfl x11 x16
  have x18 := bc c 35 61 177 true false x10 x17
  have x19 := bc c 60 35 177 false true x8 x18
  have x20 := bc c 8 60 177 true true x1 x19
  have x21 := dir c 12 185 rfl rfl x0
  have x22 := impossible c 8 177 x20 x21
  exact x22

theorem d14_15 : ¬eq c 14 15 := by
  intro hyp
  have x0 := rvNot c 4 15 (d4_15 c)
  have x1 := separate c 11 12 rfl hyp x0
  have x2 := bv c 9 8 true x1
  have x3 := refl c 14
  have x4 := dir c 11 21 rfl rfl x3
  have x5 := bc c 8 9 11 true true x2 x4
  have x6 := rev c 14 15 hyp
  have x7 := dir c 12 21 rfl rfl x6
  have x8 := impossible c 8 11 x5 x7
  exact x8

theorem d0_7 : ¬eq c 0 7 := by
  intro hyp
  have x0 := separate c 0 5 rfl hyp (d5_8 c)
  have x1 := bv c 186 191 true x0
  have x2 := refl c 0
  have x3 := separate c 0 35 rfl x2 (d5_6 c)
  have x4 := bc c 191 186 33 true true x1 x3
  have x5 := rev c 0 7 hyp
  have x6 := rvNot c 6 8 (d6_8 c)
  have x7 := separate c 5 35 rfl x5 x6
  have x8 := impossible c 191 33 x4 x7
  exact x8

theorem d1_8 : ¬eq c 1 8 := by
  intro hyp
  have x0 := rev c 1 8 hyp
  have x1 := refl c 7
  have x2 := separate c 49 50 rfl x1 (d7_8 c)
  have x3 := bv c 39 38 true x2
  have x4 := output c 38 39 rfl x0 x3
  have x5 := bv c 30 37 true x4
  have x6 := refl c 8
  have x7 := separate c 38 51 rfl x6 (d1_11 c)
  have x8 := bc c 37 30 29 true true x5 x7
  have x9 := separate c 39 51 rfl hyp (d1_11 c)
  have x10 := impossible c 37 29 x8 x9
  exact x10

theorem d1_9 : ¬eq c 1 9 := by
  intro hyp
  have x0 := rvNot c 9 10 (d9_10 c)
  have x1 := separate c 8 17 rfl hyp x0
  have x2 := bv c 4 203 true x1
  have x3 := separate c 8 20 rfl hyp (d10_14 c)
  have x4 := bc c 203 4 14 true true x2 x3
  have x5 := refl c 9
  have x6 := separate c 17 20 rfl x5 (d9_14 c)
  have x7 := impossible c 203 14 x4 x6
  exact x7

theorem d1_10 : ¬eq c 1 10 := by
  intro hyp
  have x0 := separate c 7 9 rfl hyp (d1_3 c)
  have x1 := bv c 5 3 true x0
  have x2 := separate c 7 71 rfl hyp (d1_13 c)
  have x3 := bc c 3 5 61 true true x1 x2
  have x4 := refl c 10
  have x5 := separate c 9 71 rfl x4 (d3_13 c)
  have x6 := impossible c 3 61 x3 x5
  exact x6

end QuickMap
