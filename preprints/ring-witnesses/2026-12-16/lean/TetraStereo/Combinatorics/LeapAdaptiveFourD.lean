import TetraStereo.Combinatorics.LeapAdaptiveFourC

/-! # Subtrees for the four-error query strategy, part 4 -/
namespace TetraStereo.Combinatorics.Universal.Recover.Adaptive
open Tree

def part4_1800 : Tree :=
  (ask 15 (ask 155 (ask 57 (ask 85 part4_1793 part4_1794) (ask 5 part4_1769 part4_1379)) (ask 45 (ask 9 part4_1795 part4_1796) (ask 9 part4_1775 (leaf 2)))) (ask 92 (ask 5 (ask 11 part4_1797 (leaf 2)) (leaf 2)) (ask 162 (ask 9 part4_1775 (leaf 2)) (ask 8 part4_1798 part4_1799))))

def part4_1801 : Tree :=
  (ask 55 (ask 34 (ask 6 (ask 97 (leaf 7) (leaf 5)) (leaf 5)) (ask 28 (leaf 5) (leaf 3))) (leaf 3))

def part4_1802 : Tree :=
  (ask 42 (ask 57 (leaf 3) (ask 5 (leaf 5) (leaf 3))) (ask 5 (leaf 5) (ask 20 (leaf 5) (leaf 3))))

def part4_1803 : Tree :=
  (ask 25 (ask 40 (leaf 5) (leaf 3)) (leaf 3))

def part4_1804 : Tree :=
  (ask 5 (leaf 5) (ask 35 (leaf 5) (ask 45 (leaf 5) (leaf 2))))

def part4_1805 : Tree :=
  (ask 45 (ask 55 (leaf 5) (ask 85 (leaf 5) (ask 9 (leaf 3) (leaf 2)))) (ask 5 (ask 35 (leaf 5) (leaf 2)) (leaf 2)))

def part4_1806 : Tree :=
  (ask 10 (ask 25 (leaf 5) (ask 40 (leaf 5) (leaf 3))) (ask 25 (ask 40 (leaf 5) (leaf 3)) (leaf 3)))

def part4_1807 : Tree :=
  (ask 69 (ask 4 (ask 19 (leaf 5) (leaf 3)) (leaf 3)) (ask 6 (ask 1 (leaf 5) (ask 9 (leaf 3) (leaf 2))) (ask 20 (leaf 5) (ask 48 (leaf 5) (leaf 7)))))

def part4_1808 : Tree :=
  (ask 13 (ask 132 (ask 27 (ask 62 part4_1801 part4_1802) (ask 42 part4_1769 (leaf 5))) (ask 27 (ask 42 part4_1352 (leaf 5)) (leaf 5))) (ask 27 (ask 57 (ask 10 part4_1803 (leaf 3)) (ask 147 part4_1768 part4_1769)) (ask 160 (ask 25 part4_1804 part4_1805) (ask 125 part4_1806 part4_1807))))

def part4_1809 : Tree :=
  (ask 13 (leaf 5) (ask 43 (leaf 5) (ask 5 (leaf 3) (leaf 2))))

def part4_1810 : Tree :=
  (ask 13 (ask 33 (leaf 5) (leaf 2)) (leaf 2))

def part4_1811 : Tree :=
  (ask 33 (ask 43 (leaf 5) (leaf 2)) (leaf 2))

def part4_1812 : Tree :=
  (ask 43 (leaf 5) (ask 73 (leaf 5) (ask 9 (leaf 3) (leaf 2))))

def part4_1813 : Tree :=
  (ask 13 (ask 23 (leaf 5) (ask 33 (leaf 5) (leaf 2))) (ask 23 (ask 33 (leaf 5) (leaf 2)) (leaf 2)))

def part4_1814 : Tree :=
  (ask 36 (ask 1 (leaf 5) (leaf 2)) (ask 29 (leaf 5) (ask 43 (leaf 5) (ask 50 (leaf 5) (leaf 7)))))

def part4_1815 : Tree :=
  (ask 13 (ask 28 (leaf 5) (leaf 3)) (leaf 3))

def part4_1816 : Tree :=
  (ask 9 (ask 19 (leaf 5) (leaf 2)) (leaf 2))

def part4_1817 : Tree :=
  (ask 36 (ask 1 (leaf 5) (ask 9 (leaf 3) (leaf 2))) (ask 50 (ask 10 (leaf 5) (leaf 3)) (ask 43 (leaf 5) (leaf 7))))

def part4_1818 : Tree :=
  (ask 1 (leaf 5) (ask 31 (leaf 5) (ask 9 (leaf 3) (leaf 2))))

def part4_1819 : Tree :=
  (ask 57 (leaf 3) (ask 99 (ask 4 (leaf 5) (leaf 3)) (ask 1 (leaf 5) (ask 50 (leaf 5) (leaf 7)))))

def part4_1820 : Tree :=
  (ask 64 (leaf 5) (ask 50 (ask 10 (leaf 5) (leaf 3)) (ask 99 (leaf 5) (leaf 7))))

def part4_1821 : Tree :=
  (ask 120 (leaf 5) (leaf 7))

def part4_1822 : Tree :=
  (ask 64 (ask 99 (leaf 5) (leaf 7)) (leaf 7))

def part4_1823 : Tree :=
  (ask 85 (ask 50 (leaf 5) (ask 120 (leaf 5) (leaf 7))) (ask 78 (ask 183 (ask 13 (leaf 5) (leaf 3)) (leaf 7)) (ask 1 (ask 71 (leaf 5) (leaf 7)) (ask 50 part4_1821 part4_1822))))

def part4_1824 : Tree :=
  (ask 148 (ask 92 (ask 23 (ask 53 part4_1809 part4_1810) (ask 13 part4_1811 (leaf 2))) (ask 183 (ask 13 (leaf 5) part4_1812) (ask 8 part4_1813 part4_1814))) (ask 8 (ask 113 (ask 17 part4_1815 part4_1809) (ask 64 part4_1816 part4_1817)) (ask 36 (ask 176 part4_1818 part4_1819) (ask 29 part4_1820 part4_1823))))

def part4_1825 : Tree :=
  (ask 207 (leaf 7) (leaf 5))

def part4_1826 : Tree :=
  (ask 46 (ask 39 (ask 11 (ask 172 (leaf 7) part4_1825) (ask 81 (leaf 7) (leaf 5))) (ask 144 (leaf 7) (ask 6 (leaf 5) (leaf 3)))) (ask 11 (ask 81 (leaf 7) (leaf 5)) (leaf 5)))

def part4_1827 : Tree :=
  (ask 39 (ask 46 (ask 74 (leaf 7) (leaf 5)) (ask 22 (leaf 5) (leaf 3))) (leaf 5))

def part4_1828 : Tree :=
  (ask 88 (ask 4 (ask 11 (ask 172 (leaf 7) (leaf 5)) (leaf 5)) (ask 10 (leaf 5) (leaf 3))) (leaf 3))

def part4_1829 : Tree :=
  (ask 18 (ask 39 (ask 11 (ask 207 (leaf 7) (leaf 5)) (leaf 5)) (ask 15 (leaf 5) (leaf 3))) (leaf 3))

def part4_1830 : Tree :=
  (ask 15 (leaf 5) (ask 30 (leaf 5) (leaf 3)))

def part4_1831 : Tree :=
  (ask 17 (ask 47 (leaf 3) (ask 10 (leaf 5) (leaf 3))) (ask 10 (leaf 5) (ask 40 (leaf 5) (leaf 3))))

def part4_1832 : Tree :=
  (ask 17 (ask 10 (leaf 5) (ask 40 (leaf 5) (leaf 3))) (leaf 5))

def part4_1833 : Tree :=
  (ask 11 (ask 4 (ask 207 (leaf 7) (leaf 5)) (leaf 5)) (ask 5 (leaf 5) (leaf 2)))

def part4_1834 : Tree :=
  (ask 5 (ask 13 (leaf 5) (ask 23 (leaf 5) (leaf 2))) (ask 15 (ask 13 (leaf 5) (leaf 2)) (leaf 2)))

def part4_1835 : Tree :=
  (ask 15 (leaf 5) (ask 45 (leaf 5) (ask 5 (leaf 3) (leaf 2))))

def part4_1836 : Tree :=
  (ask 137 (ask 102 (ask 67 (ask 4 part4_1826 part4_1827) (ask 207 part4_1828 part4_1809)) (ask 67 (ask 172 part4_1829 part4_1830) (ask 2 part4_1831 part4_1832))) (ask 102 (ask 172 (ask 67 part4_1833 part4_1834) (ask 2 part4_1752 (leaf 5))) (ask 2 (ask 62 part4_1835 (leaf 5)) (leaf 5))))

def part4_1837 : Tree :=
  (ask 187 (ask 54 (ask 26 (ask 117 (leaf 7) (leaf 5)) (leaf 5)) (ask 18 (leaf 5) (leaf 3))) (leaf 5))

def part4_1838 : Tree :=
  (ask 10 (leaf 5) (ask 13 (leaf 5) (ask 28 (leaf 5) (leaf 3))))

def part4_1839 : Tree :=
  (ask 10 (leaf 5) (ask 8 (leaf 5) (ask 18 (leaf 5) (leaf 2))))

def part4_1840 : Tree :=
  (ask 15 (leaf 5) (ask 13 (leaf 5) (leaf 2)))

def part4_1841 : Tree :=
  (ask 8 (leaf 5) (ask 23 (leaf 5) (leaf 3)))

def part4_1842 : Tree :=
  (ask 19 (ask 14 (leaf 5) (leaf 3)) (ask 26 (leaf 5) (ask 40 (leaf 5) (ask 103 (leaf 5) (leaf 7)))))

def part4_1843 : Tree :=
  (ask 5 (ask 47 (ask 152 (ask 82 part4_1837 part4_1838) (ask 17 part4_1839 (leaf 5))) (leaf 5)) (ask 173 (leaf 5) (ask 110 (ask 2 part4_1840 (leaf 5)) (ask 33 part4_1841 part4_1842))))

def part4_1844 : Tree :=
  (ask 118 (ask 34 (ask 6 (ask 20 part4_773 (leaf 5)) (leaf 5)) (ask 28 (leaf 5) (leaf 3))) (leaf 3))

def part4_1845 : Tree :=
  (ask 2 (ask 17 (leaf 3) (ask 18 (leaf 5) (leaf 3))) (ask 18 (leaf 5) (ask 33 (leaf 5) (leaf 3))))

def part4_1846 : Tree :=
  (ask 73 (leaf 5) (ask 103 (leaf 5) (ask 5 (leaf 3) (leaf 2))))

def part4_1847 : Tree :=
  (ask 58 (leaf 5) (ask 73 (leaf 5) (leaf 3)))

def part4_1848 : Tree :=
  (ask 28 (ask 43 (leaf 5) (leaf 3)) (leaf 3))

def part4_1849 : Tree :=
  (ask 43 (leaf 5) (ask 73 (leaf 5) (ask 5 (leaf 3) (leaf 2))))

def part4_1850 : Tree :=
  (ask 23 (leaf 5) (ask 33 (leaf 5) (ask 63 (leaf 5) (leaf 2))))

def part4_1851 : Tree :=
  (ask 23 (ask 73 (leaf 5) (ask 103 (leaf 5) (ask 5 (leaf 3) (leaf 2)))) (ask 33 (ask 63 (leaf 5) (leaf 2)) (leaf 2)))

def part4_1852 : Tree :=
  (ask 28 (ask 43 (leaf 5) (ask 58 (leaf 5) (leaf 3))) (ask 43 (ask 58 (leaf 5) (leaf 3)) (leaf 3)))

def part4_1853 : Tree :=
  (ask 41 (ask 1 (ask 16 (leaf 5) (leaf 3)) (leaf 3)) (ask 20 (ask 55 (leaf 5) (ask 5 (leaf 3) (leaf 2))) (ask 34 (leaf 5) (ask 48 (leaf 5) (leaf 7)))))

def part4_1854 : Tree :=
  (ask 13 (ask 62 (ask 167 (ask 27 part4_1844 part4_1845) (ask 43 (leaf 5) part4_1846)) (ask 28 (leaf 5) (ask 43 (leaf 5) part4_1847))) (ask 167 (ask 17 (ask 28 part4_1674 (leaf 3)) (ask 47 part4_1848 part4_1849)) (ask 118 (ask 43 part4_1850 part4_1851) (ask 153 part4_1852 part4_1853))))

def part4_1855 : Tree :=
  (ask 33 (leaf 5) (ask 43 (leaf 5) (leaf 2)))

def part4_1856 : Tree :=
  (ask 74 (ask 9 (leaf 5) (ask 5 (leaf 3) (leaf 2))) (ask 11 (leaf 5) (ask 60 (leaf 5) (ask 158 (leaf 5) (leaf 7)))))

def part4_1857 : Tree :=
  (ask 60 (ask 55 (leaf 5) (ask 9 (leaf 3) (leaf 2))) (ask 11 (ask 1 (leaf 5) (leaf 3)) (ask 158 (leaf 5) (leaf 7))))

def part4_1858 : Tree :=
  (ask 19 (leaf 5) (ask 49 (leaf 5) (ask 5 (leaf 3) (leaf 2))))

def part4_1859 : Tree :=
  (ask 32 (leaf 3) (ask 11 (ask 1 (leaf 5) (leaf 3)) (ask 4 (leaf 5) (ask 60 (leaf 5) (leaf 7)))))

def part4_1860 : Tree :=
  (ask 46 (leaf 5) (ask 95 (ask 10 (leaf 5) (leaf 3)) (ask 81 (leaf 5) (leaf 7))))

def part4_1861 : Tree :=
  (ask 95 (leaf 5) (leaf 7))

def part4_1862 : Tree :=
  (ask 123 (ask 158 (leaf 5) (leaf 7)) (leaf 7))

def part4_1863 : Tree :=
  (ask 130 (ask 60 (leaf 5) (ask 95 (leaf 5) (leaf 7))) (ask 39 (ask 144 (ask 4 (leaf 5) (leaf 3)) (leaf 7)) (ask 46 (ask 81 (leaf 5) (leaf 7)) (ask 60 part4_1861 part4_1862))))

def part4_1864 : Tree :=
  (ask 88 (ask 172 (ask 13 (ask 23 part4_1855 part4_1811) (ask 23 part4_1811 (leaf 2))) (ask 123 (ask 13 (leaf 5) part4_1812) (ask 18 part4_1813 part4_1856))) (ask 18 (ask 123 (ask 27 part4_1815 part4_1752) (ask 4 part4_1816 part4_1857)) (ask 74 (ask 144 part4_1858 part4_1859) (ask 11 part4_1860 part4_1863))))

def part4_1865 : Tree :=
  (ask 55 (ask 13 (ask 6 (ask 34 part4_773 (leaf 5)) (leaf 5)) (ask 10 (leaf 5) (leaf 3))) (leaf 3))

def part4_1866 : Tree :=
  (ask 42 (ask 57 (leaf 3) (ask 5 (leaf 5) (leaf 3))) (ask 5 (leaf 5) (ask 35 (leaf 5) (leaf 3))))

def part4_1867 : Tree :=
  (ask 25 (leaf 5) (ask 40 (leaf 5) (leaf 3)))

def part4_1868 : Tree :=
  (ask 5 (ask 10 (leaf 5) (leaf 3)) (leaf 3))

def part4_1869 : Tree :=
  (ask 50 (leaf 5) (ask 80 (leaf 5) (ask 6 (leaf 3) (leaf 2))))

def part4_1870 : Tree :=
  (ask 35 (leaf 5) (ask 50 (leaf 5) (leaf 3)))

def part4_1871 : Tree :=
  (ask 35 (leaf 5) (ask 65 (leaf 5) (ask 9 (leaf 3) (leaf 2))))

def part4_1872 : Tree :=
  (ask 90 (leaf 5) (leaf 7))

def part4_1873 : Tree :=
  (ask 132 (leaf 3) (ask 6 (ask 1 (leaf 5) (leaf 3)) (ask 13 (leaf 5) (ask 34 (leaf 5) part4_1872))))

def part4_1874 : Tree :=
  (ask 27 (ask 20 (ask 132 (ask 62 part4_1865 part4_1866) (ask 10 (leaf 5) part4_1867)) (ask 42 (ask 57 (leaf 3) part4_1868) (ask 72 part4_1868 part4_1869))) (ask 55 (ask 5 (leaf 5) (ask 20 (leaf 5) part4_1870)) (ask 160 (ask 5 (leaf 5) part4_1871) (ask 20 part4_1352 part4_1873))))

def part4_1875 : Tree :=
  (ask 30 (leaf 5) (leaf 2))

def part4_1876 : Tree :=
  (ask 20 (leaf 5) (ask 30 (leaf 5) (leaf 2)))

def part4_1877 : Tree :=
  (ask 28 (leaf 5) (ask 6 (leaf 3) (leaf 2)))

def part4_1878 : Tree :=
  (ask 26 (ask 1 (leaf 5) (leaf 3)) (ask 19 (leaf 5) (ask 110 (leaf 5) (leaf 7))))

def part4_1879 : Tree :=
  (ask 38 (leaf 5) (ask 6 (leaf 3) (leaf 2)))

def part4_1880 : Tree :=
  (ask 54 (ask 4 (leaf 5) (leaf 3)) (ask 26 (leaf 5) (ask 40 (leaf 5) (ask 138 (leaf 5) (leaf 7)))))

def part4_1881 : Tree :=
  (ask 40 (ask 20 (leaf 5) (leaf 3)) (ask 26 (leaf 5) (ask 54 (leaf 5) (leaf 7))))

def part4_1882 : Tree :=
  (ask 26 (leaf 5) (ask 201 (ask 11 (leaf 5) (leaf 3)) (ask 40 (leaf 5) (leaf 7))))

def part4_1883 : Tree :=
  (ask 138 (leaf 5) (leaf 7))

def part4_1884 : Tree :=
  (ask 110 (ask 145 (leaf 5) (leaf 7)) (leaf 7))

def part4_1885 : Tree :=
  (ask 40 (ask 110 (leaf 5) (ask 145 (leaf 5) (leaf 7))) (ask 26 (ask 61 (leaf 5) (leaf 7)) (ask 54 (ask 89 (leaf 5) (leaf 7)) (ask 103 part4_1883 part4_1884))))

def part4_1886 : Tree :=
  (ask 5 (ask 40 (ask 10 (leaf 5) (ask 20 (leaf 5) part4_1875)) (ask 145 (ask 10 part4_1876 part4_1162) (ask 33 part4_1877 part4_1878))) (ask 33 (ask 103 (ask 8 (leaf 5) part4_1879) (ask 117 (leaf 3) part4_1880)) (ask 19 (ask 89 (leaf 5) part4_1881) (ask 96 part4_1882 part4_1885))))

def part4_1887 : Tree :=
  (ask 31 (leaf 5) (ask 5 (leaf 3) (leaf 2)))

def part4_1888 : Tree :=
  (ask 5 (ask 10 (leaf 5) (leaf 3)) (ask 19 (leaf 5) (ask 33 (leaf 5) (ask 166 (leaf 5) (leaf 7)))))

def part4_1889 : Tree :=
  (ask 54 (ask 9 (leaf 5) (leaf 2)) (ask 5 (leaf 5) (ask 33 (leaf 5) (ask 61 (leaf 5) (leaf 7)))))

def part4_1890 : Tree :=
  (ask 96 (ask 1 (leaf 5) (ask 9 (leaf 3) (leaf 2))) (ask 33 (leaf 5) (ask 89 (leaf 5) (leaf 7))))

def part4_1891 : Tree :=
  (ask 33 (leaf 5) (ask 96 (leaf 5) (ask 138 (leaf 5) (ask 5 (leaf 3) (leaf 7)))))

def part4_1892 : Tree :=
  (ask 103 (leaf 5) (leaf 7))

def part4_1893 : Tree :=
  (ask 96 (ask 166 (leaf 5) (leaf 7)) (leaf 7))

def part4_1894 : Tree :=
  (ask 61 (ask 96 (leaf 5) (ask 166 (leaf 5) (leaf 7))) (ask 5 (ask 110 (leaf 5) (leaf 7)) (ask 19 (ask 89 (leaf 5) (leaf 7)) (ask 33 part4_1892 part4_1893))))

def part4_1895 : Tree :=
  (ask 131 (ask 61 (ask 6 (leaf 5) (ask 21 (leaf 5) part4_209)) (ask 96 (ask 1 (leaf 5) part4_1887) (ask 47 (leaf 3) part4_1888))) (ask 40 (ask 145 (ask 5 (leaf 5) part4_1000) (ask 82 (leaf 2) part4_1889)) (ask 54 (ask 19 (leaf 5) part4_1890) (ask 173 part4_1891 part4_1894))))

def part4_1896 : Tree :=
  (ask 4 (leaf 5) (ask 14 (leaf 5) (leaf 2)))

def part4_1897 : Tree :=
  (ask 33 (ask 8 (leaf 5) (leaf 3)) (ask 40 (ask 5 (leaf 5) (leaf 3)) (ask 54 (leaf 5) (leaf 7))))

def part4_1898 : Tree :=
  (ask 82 (leaf 3) (ask 103 (ask 8 (leaf 5) (leaf 3)) (ask 54 (leaf 5) (ask 110 (leaf 5) (leaf 7)))))

def part4_1899 : Tree :=
  (ask 33 (leaf 5) (ask 124 (ask 9 (leaf 5) (leaf 3)) (ask 138 (leaf 5) (leaf 7))))

def part4_1900 : Tree :=
  (ask 96 (leaf 5) (leaf 7))

def part4_1901 : Tree :=
  (ask 89 (ask 124 (leaf 5) (leaf 7)) (leaf 7))

def part4_1902 : Tree :=
  (ask 54 (ask 89 (leaf 5) (ask 124 (leaf 5) (leaf 7))) (ask 5 (ask 110 (leaf 5) (leaf 7)) (ask 33 (ask 138 (leaf 5) (leaf 7)) (ask 61 part4_1900 part4_1901))))

def part4_1903 : Tree :=
  (ask 208 (leaf 5) (ask 33 (ask 8 (leaf 5) (leaf 3)) (ask 5 (leaf 5) (leaf 7))))

def part4_1904 : Tree :=
  (ask 208 (ask 8 (leaf 5) (ask 23 (leaf 5) (leaf 3))) (ask 117 (leaf 3) (ask 180 (ask 10 (leaf 5) (leaf 3)) (ask 173 (leaf 5) (leaf 7)))))

def part4_1905 : Tree :=
  (ask 173 (ask 208 (leaf 5) (leaf 7)) (leaf 7))

def part4_1906 : Tree :=
  (ask 145 (ask 5 (leaf 5) (ask 40 (leaf 5) (leaf 7))) (ask 54 (ask 159 (ask 4 (leaf 5) (leaf 3)) (ask 40 (leaf 2) (leaf 7))) (ask 5 (ask 40 (leaf 5) (leaf 7)) (ask 61 part4_1900 part4_1905))))

def part4_1907 : Tree :=
  (ask 110 (leaf 5) (ask 145 (leaf 5) (ask 180 (leaf 5) (leaf 7))))

def part4_1908 : Tree :=
  (ask 110 (ask 180 (leaf 5) (leaf 7)) (leaf 7))

def part4_1909 : Tree :=
  (ask 145 (ask 110 (leaf 5) (ask 180 (leaf 5) (leaf 7))) (ask 89 (ask 194 (ask 4 (leaf 5) (leaf 3)) (leaf 7)) (ask 33 (ask 103 (leaf 5) (leaf 7)) (ask 61 part4_1900 part4_1908))))

def part4_1910 : Tree :=
  (ask 54 (ask 89 (leaf 5) (leaf 7)) (ask 61 (ask 96 (leaf 5) (leaf 7)) (leaf 7)))

def part4_1911 : Tree :=
  (ask 92 (ask 61 (ask 22 (leaf 7) (ask 57 (leaf 7) (leaf 5))) (leaf 7)) (ask 131 (ask 61 (leaf 5) (ask 96 (leaf 5) (leaf 7))) (ask 40 (ask 145 part4_488 (leaf 7)) (ask 33 part4_1892 part4_1910))))

def part4_1912 : Tree :=
  (ask 54 (leaf 3) (leaf 7))

def part4_1913 : Tree :=
  (ask 89 (leaf 5) (leaf 7))

def part4_1914 : Tree :=
  (ask 173 (leaf 5) (leaf 7))

def part4_1915 : Tree :=
  (ask 54 (leaf 5) (leaf 7))

def part4_1916 : Tree :=
  (ask 103 (ask 173 (leaf 5) (leaf 7)) (leaf 7))

def part4_1917 : Tree :=
  (ask 124 (leaf 5) (ask 159 (leaf 5) (leaf 7)))

def part4_1918 : Tree :=
  (ask 124 (ask 159 (leaf 5) (leaf 7)) (leaf 7))

def part4_1919 : Tree :=
  (ask 9 (ask 89 (ask 124 (leaf 5) (leaf 7)) (leaf 7)) (ask 16 (ask 61 (ask 96 (leaf 5) (leaf 7)) (leaf 7)) (ask 33 (ask 103 part4_1914 (leaf 7)) (ask 40 part4_1884 (leaf 7)))))

def part4_1920 : Tree :=
  (ask 15 (ask 40 (ask 110 (leaf 5) (ask 145 (leaf 5) (leaf 7))) (ask 33 (ask 103 (leaf 5) part4_1912) (ask 54 part4_1913 part4_1884))) (ask 8 (ask 33 (ask 103 (leaf 5) part4_1914) (ask 29 part4_1915 part4_1916)) (ask 54 (ask 89 part4_1917 part4_1918) (ask 2 (leaf 7) part4_1919))))

def part4_1921 : Tree :=
  (ask 19 (ask 159 (ask 194 (leaf 5) (ask 89 part4_1896 part4_1897)) (ask 40 (ask 5 part4_1830 part4_1898) (ask 103 part4_1899 part4_1902))) (ask 138 (ask 103 (ask 173 (leaf 5) part4_1903) (ask 33 part4_1904 part4_1906)) (ask 5 (ask 40 part4_1907 part4_1909) (ask 1 part4_1911 part4_1920))))

def part4_1922 : Tree :=
  (ask 12 (ask 117 (ask 103 (ask 19 part4_1748 part4_1761) (ask 40 part4_1776 part4_1782)) (ask 22 (ask 43 part4_1792 part4_1800) (ask 15 part4_1808 part4_1824))) (ask 68 (ask 25 (ask 32 part4_1836 part4_1843) (ask 53 part4_1854 part4_1864)) (ask 75 (ask 180 part4_1874 part4_1886) (ask 26 part4_1895 part4_1921))))

def part4_1923 : Tree :=
  (ask 17 (ask 24 (ask 31 (ask 38 (leaf 7) part4_1490) (ask 66 (leaf 7) part4_1527)) (ask 64 (leaf 7) (ask 59 (leaf 7) (leaf 5)))) (ask 22 (leaf 7) (ask 92 (leaf 7) (leaf 5))))

def part4_1924 : Tree :=
  (ask 117 (leaf 7) (ask 152 (leaf 7) (leaf 5)))

def part4_1925 : Tree :=
  (ask 57 (ask 8 (ask 29 (ask 10 part4_1923 (leaf 7)) (ask 64 part4_1012 part4_253)) (ask 103 (ask 29 part4_41 part4_194) (ask 43 part4_203 (leaf 5)))) (ask 47 (ask 54 (ask 103 part4_1924 part4_131) (ask 159 (leaf 7) part4_1002)) (ask 117 (ask 152 (leaf 7) (leaf 5)) (leaf 5))))

def part4_1926 : Tree :=
  (ask 54 (ask 103 (leaf 7) (ask 138 (leaf 7) (leaf 5))) (ask 89 (leaf 7) (leaf 5)))

def part4_1927 : Tree :=
  (ask 15 (ask 26 (ask 61 (ask 47 part4_1926 part4_345) (ask 166 (leaf 7) part4_360)) (ask 61 (ask 96 (leaf 7) (leaf 5)) (leaf 5))) (ask 26 (leaf 7) (ask 61 (leaf 7) (ask 96 (leaf 7) (leaf 5)))))

def part4_1928 : Tree :=
  (ask 173 (leaf 7) (ask 208 (leaf 7) (leaf 5)))

def part4_1929 : Tree :=
  (ask 138 (ask 26 (ask 47 (ask 54 part4_1928 part4_186) (ask 117 (leaf 7) (leaf 5))) (ask 47 (ask 61 (leaf 7) (leaf 5)) (leaf 3))) (ask 173 (ask 208 (leaf 7) (leaf 5)) (leaf 5)))

def part4_1930 : Tree :=
  (ask 138 (ask 173 (ask 208 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5))

def part4_1931 : Tree :=
  (ask 208 (ask 47 (ask 54 (ask 61 part4_37 part4_169) (ask 89 (leaf 7) (leaf 5))) (ask 89 (ask 117 (leaf 7) (leaf 5)) (ask 1 (leaf 3) (leaf 2)))) (ask 68 (ask 103 (leaf 7) (leaf 5)) (leaf 5)))

def part4_1932 : Tree :=
  (ask 61 (ask 47 (ask 68 (ask 166 (leaf 7) (leaf 5)) (ask 14 (leaf 5) (leaf 3))) (leaf 3)) (ask 20 (leaf 5) (ask 2 (leaf 5) (leaf 3))))

def part4_1933 : Tree :=
  (ask 61 (ask 26 (ask 68 (leaf 7) (leaf 5)) (ask 2 (leaf 5) (leaf 3))) (leaf 5))

def part4_1934 : Tree :=
  (ask 68 (ask 26 (ask 47 (ask 54 part4_226 part4_186) (ask 187 (leaf 7) (leaf 5))) (ask 61 (leaf 7) (leaf 5))) (ask 103 (ask 138 (leaf 7) (leaf 5)) (leaf 5)))

def part4_1935 : Tree :=
  (ask 47 (ask 138 (ask 187 (leaf 7) (leaf 5)) (ask 6 (leaf 5) (leaf 3))) (leaf 5))

def part4_1936 : Tree :=
  (ask 54 (ask 117 (ask 61 (ask 68 (leaf 7) (leaf 5)) (leaf 5)) (ask 9 (leaf 5) (leaf 3))) (leaf 3))

def part4_1937 : Tree :=
  (ask 96 (ask 68 (ask 117 (leaf 7) (leaf 5)) (leaf 5)) (ask 24 (leaf 5) (ask 2 (leaf 3) (leaf 2))))

def part4_1938 : Tree :=
  (ask 20 (leaf 5) (ask 14 (leaf 5) (leaf 3)))

def part4_1939 : Tree :=
  (ask 12 (ask 131 (ask 68 (ask 1 part4_1925 part4_1927) (ask 103 part4_1929 part4_1930)) (ask 96 (ask 26 part4_1931 part4_1932) (ask 201 part4_1933 (leaf 5)))) (ask 152 (ask 96 (ask 117 part4_1934 part4_1935) (ask 26 part4_1936 part4_904)) (ask 187 (ask 47 part4_1937 part4_1938) (leaf 5))))

def part4_1940 : Tree :=
  (ask 124 (leaf 7) (ask 159 (leaf 7) (leaf 5)))

def part4_1941 : Tree :=
  (ask 54 (ask 26 (ask 47 (ask 68 part4_1940 part4_131) (ask 117 (leaf 7) (leaf 5))) (ask 96 (leaf 7) (leaf 5))) (ask 124 (ask 159 (leaf 7) (leaf 5)) (leaf 5)))

def part4_1942 : Tree :=
  (ask 68 (ask 124 (ask 138 (leaf 7) (leaf 5)) (ask 1 (leaf 5) (leaf 3))) (leaf 5))

def part4_1943 : Tree :=
  (ask 54 (ask 47 (ask 68 (leaf 7) (leaf 5)) (leaf 5)) (ask 6 (leaf 5) (leaf 3)))

def part4_1944 : Tree :=
  (ask 103 (ask 12 (ask 26 (ask 54 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5)) (ask 10 (leaf 5) (leaf 3)))

def part4_1945 : Tree :=
  (ask 55 (leaf 5) (ask 11 (leaf 3) (leaf 2)))

def part4_1946 : Tree :=
  (ask 61 (ask 68 (ask 124 (leaf 7) (leaf 5)) (leaf 5)) (ask 22 (leaf 5) (leaf 3)))

def part4_1947 : Tree :=
  (ask 35 (leaf 5) (ask 9 (leaf 3) (leaf 2)))

def part4_1948 : Tree :=
  (ask 35 (leaf 5) (leaf 2))

def part4_1949 : Tree :=
  (ask 89 (ask 61 (ask 12 (ask 103 part4_1941 part4_1942) (ask 187 part4_1943 (leaf 5))) (ask 201 (ask 40 part4_1944 (leaf 3)) (ask 25 (leaf 5) part4_1945))) (ask 54 (ask 159 (ask 47 part4_1946 part4_1947) (ask 15 part4_1378 part4_1379)) (ask 15 (leaf 5) (ask 25 (leaf 5) part4_1948))))

def part4_1950 : Tree :=
  (ask 47 (ask 19 (ask 61 (ask 68 part4_1924 part4_131) (ask 96 (leaf 7) (leaf 5))) (ask 54 (leaf 7) (leaf 5))) (ask 117 (ask 152 (leaf 7) (leaf 5)) (leaf 5)))

def part4_1951 : Tree :=
  (ask 68 (ask 208 (ask 47 (leaf 7) (leaf 5)) (ask 1 (leaf 5) (leaf 3))) (leaf 5))

def part4_1952 : Tree :=
  (ask 47 (ask 68 (ask 96 (leaf 7) (leaf 5)) (leaf 5)) (ask 14 (leaf 5) (leaf 3)))

def part4_1953 : Tree :=
  (ask 19 (ask 26 (ask 47 (ask 68 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5)) (ask 10 (leaf 5) (leaf 3)))

def part4_1954 : Tree :=
  (ask 40 (leaf 5) (ask 6 (leaf 3) (leaf 2)))

def part4_1955 : Tree :=
  (ask 61 (ask 68 (ask 117 (leaf 7) (leaf 5)) (leaf 5)) (ask 4 (leaf 5) (leaf 3)))

def part4_1956 : Tree :=
  (ask 30 (leaf 5) (ask 2 (leaf 3) (leaf 2)))

def part4_1957 : Tree :=
  (ask 12 (ask 124 (ask 26 (ask 103 part4_1950 part4_1951) (ask 61 part4_1952 (leaf 5))) (ask 194 (ask 40 part4_1953 (leaf 3)) (ask 10 (leaf 5) part4_1954))) (ask 47 (ask 152 (ask 54 part4_1955 part4_1956) (ask 10 part4_1876 part4_1162)) (ask 10 (leaf 5) (ask 20 (leaf 5) part4_1875))))

def part4_1958 : Tree :=
  (ask 31 (ask 52 (ask 24 (ask 38 (leaf 7) (leaf 5)) (leaf 5)) (ask 1 (leaf 5) (leaf 3))) (ask 25 (ask 40 (leaf 5) (leaf 3)) (leaf 3)))

def part4_1959 : Tree :=
  (ask 55 (leaf 5) (ask 85 (leaf 5) (ask 9 (leaf 3) (leaf 2))))

def part4_1960 : Tree :=
  (ask 55 (leaf 5) (ask 70 (leaf 5) (leaf 3)))

def part4_1961 : Tree :=
  (ask 40 (ask 55 (leaf 5) (leaf 3)) (leaf 3))

def part4_1962 : Tree :=
  (ask 40 (leaf 5) (ask 70 (leaf 5) (ask 6 (leaf 3) (leaf 2))))

def part4_1963 : Tree :=
  (ask 55 (ask 70 (leaf 5) (leaf 3)) (leaf 3))

def part4_1964 : Tree :=
  (ask 40 (leaf 5) (ask 55 (leaf 5) (ask 70 (leaf 5) (leaf 3))))

def part4_1965 : Tree :=
  (ask 40 (ask 55 (leaf 5) (ask 70 (leaf 5) (leaf 3))) (ask 55 (ask 70 (leaf 5) (leaf 3)) (leaf 3)))

def part4_1966 : Tree :=
  (ask 45 (leaf 5) (leaf 7))

def part4_1967 : Tree :=
  (ask 87 (leaf 3) (ask 24 (ask 4 (leaf 5) (leaf 3)) (ask 31 (leaf 5) (ask 38 (leaf 5) part4_1966))))

def part4_1968 : Tree :=
  (ask 10 (ask 122 (ask 17 (ask 87 part4_1958 part4_1867) (ask 25 (leaf 5) part4_1959)) (ask 25 (leaf 5) (ask 40 (leaf 5) part4_1960))) (ask 17 (ask 25 (ask 2 part4_1961 part4_1962) (ask 40 part4_1963 (leaf 3))) (ask 80 (ask 25 part4_1964 part4_1965) (ask 185 part4_1867 part4_1967))))

def part4_1969 : Tree :=
  (ask 93 (leaf 7) (ask 128 (leaf 7) (leaf 5)))

def part4_1970 : Tree :=
  (ask 58 (ask 51 (ask 44 (ask 72 part4_1969 part4_30) (ask 79 (leaf 7) (leaf 5))) (ask 156 (leaf 7) (ask 12 (leaf 5) (leaf 3)))) (ask 93 (ask 128 (leaf 7) (leaf 5)) (leaf 5)))

def part4_1971 : Tree :=
  (ask 51 (ask 58 (ask 86 (leaf 7) (leaf 5)) (ask 4 (leaf 5) (leaf 3))) (leaf 5))

def part4_1972 : Tree :=
  (ask 79 (ask 16 (ask 58 (ask 72 (leaf 7) (leaf 5)) (leaf 5)) (ask 4 (leaf 5) (leaf 3))) (leaf 3))

def part4_1973 : Tree :=
  (ask 25 (leaf 5) (ask 19 (leaf 5) (ask 11 (leaf 3) (leaf 2))))

def part4_1974 : Tree :=
  (ask 51 (ask 58 (ask 44 (leaf 7) (leaf 5)) (ask 1 (leaf 5) (leaf 3))) (ask 27 (leaf 5) (ask 11 (leaf 3) (leaf 2))))

def part4_1975 : Tree :=
  (ask 15 (ask 30 (leaf 5) (leaf 3)) (leaf 3))

def part4_1976 : Tree :=
  (ask 15 (leaf 5) (ask 45 (leaf 5) (ask 11 (leaf 3) (leaf 2))))

def part4_1977 : Tree :=
  (ask 15 (ask 25 (leaf 5) (leaf 2)) (leaf 2))

def part4_1978 : Tree :=
  (ask 9 (ask 16 (ask 37 (ask 93 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5)) (ask 15 (leaf 5) (ask 1 (leaf 3) (leaf 2))))

def part4_1979 : Tree :=
  (ask 15 (ask 25 (leaf 5) (ask 35 (leaf 5) (leaf 2))) (ask 25 (ask 35 (leaf 5) (leaf 2)) (leaf 2)))

def part4_1980 : Tree :=
  (ask 55 (leaf 5) (ask 85 (leaf 5) (ask 11 (leaf 3) (leaf 2))))

def part4_1981 : Tree :=
  (ask 35 (leaf 5) (ask 45 (leaf 5) (leaf 2)))

def part4_1982 : Tree :=
  (ask 35 (ask 45 (leaf 5) (leaf 2)) (leaf 2))

def part4_1983 : Tree :=
  (ask 23 (ask 9 (ask 37 (ask 16 part4_1970 part4_1971) (ask 177 part4_1972 part4_1973)) (ask 149 (ask 72 part4_1974 part4_1975) (ask 35 part4_1976 part4_1977))) (ask 65 (ask 58 (ask 163 part4_1978 part4_1979) (ask 25 (leaf 5) part4_1980)) (ask 15 (ask 25 part4_1981 part4_1982) (ask 25 part4_1982 (leaf 2)))))

def part4_1984 : Tree :=
  (ask 120 (ask 36 (ask 22 (ask 29 part4_203 (leaf 5)) (leaf 5)) (ask 30 (leaf 5) (leaf 3))) (leaf 3))

def part4_1985 : Tree :=
  (ask 23 (ask 38 (leaf 3) (ask 10 (leaf 5) (leaf 3))) (ask 10 (leaf 5) (ask 25 (leaf 5) (leaf 3))))

def part4_1986 : Tree :=
  (ask 75 (leaf 5) (ask 105 (leaf 5) (ask 11 (leaf 3) (leaf 2))))

def part4_1987 : Tree :=
  (ask 60 (leaf 5) (ask 75 (leaf 5) (leaf 3)))

def part4_1988 : Tree :=
  (ask 45 (ask 60 (leaf 5) (leaf 3)) (leaf 3))

def part4_1989 : Tree :=
  (ask 30 (ask 45 (leaf 5) (leaf 3)) (leaf 3))

def part4_1990 : Tree :=
  (ask 45 (leaf 5) (ask 75 (leaf 5) (ask 11 (leaf 3) (leaf 2))))

def part4_1991 : Tree :=
  (ask 25 (leaf 5) (ask 35 (leaf 5) (ask 55 (leaf 5) (leaf 2))))

def part4_1992 : Tree :=
  (ask 35 (ask 75 (leaf 5) (ask 105 (leaf 5) (ask 11 (leaf 3) (leaf 2)))) (ask 25 (ask 55 (leaf 5) (leaf 2)) (leaf 2)))

def part4_1993 : Tree :=
  (ask 30 (ask 45 (leaf 5) (ask 60 (leaf 5) (leaf 3))) (ask 45 (ask 60 (leaf 5) (leaf 3)) (leaf 3)))

def part4_1994 : Tree :=
  (ask 29 (ask 9 (ask 24 (leaf 5) (leaf 3)) (leaf 3)) (ask 50 (ask 45 (leaf 5) (ask 11 (leaf 3) (leaf 2))) (ask 1 (leaf 5) (ask 22 (leaf 5) (leaf 7)))))

def part4_1995 : Tree :=
  (ask 15 (ask 8 (ask 113 (ask 43 part4_1984 part4_1985) (ask 45 (leaf 5) part4_1986)) (ask 30 (leaf 5) (ask 45 (leaf 5) part4_1987))) (ask 113 (ask 23 (ask 30 part4_1988 (leaf 3)) (ask 53 part4_1989 part4_1990)) (ask 120 (ask 45 part4_1991 part4_1992) (ask 85 part4_1993 part4_1994))))

def part4_1996 : Tree :=
  (ask 36 (ask 29 (ask 43 (ask 57 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5)) (ask 15 (leaf 5) (leaf 3)))

def part4_1997 : Tree :=
  (ask 20 (leaf 5) (ask 30 (leaf 5) (ask 40 (leaf 5) (leaf 2))))

def part4_1998 : Tree :=
  (ask 20 (leaf 5) (ask 35 (leaf 5) (ask 65 (leaf 5) (leaf 3))))

def part4_1999 : Tree :=
  (ask 120 (leaf 5) (ask 1 (ask 11 (leaf 5) (leaf 3)) (ask 29 (leaf 5) (ask 85 (leaf 5) (leaf 7)))))

def part4_2000 : Tree :=
  (ask 8 (ask 92 (ask 113 (ask 22 part4_1996 part4_1352) (ask 15 (leaf 5) part4_1378)) (leaf 5)) (ask 50 (leaf 5) (ask 155 (ask 10 (leaf 5) part4_1997) (ask 15 part4_1998 part4_1999))))

def part4_2001 : Tree :=
  (ask 45 (leaf 5) (ask 75 (leaf 5) (ask 1 (leaf 3) (leaf 2))))

def part4_2002 : Tree :=
  (ask 16 (ask 1 (leaf 5) (leaf 2)) (ask 9 (leaf 5) (ask 170 (leaf 5) (leaf 7))))

def part4_2003 : Tree :=
  (ask 45 (leaf 5) (ask 60 (leaf 5) (ask 75 (leaf 5) (leaf 3))))

def part4_2004 : Tree :=
  (ask 45 (ask 60 (leaf 5) (ask 75 (leaf 5) (leaf 3))) (ask 60 (ask 75 (leaf 5) (leaf 3)) (leaf 3)))

def part4_2005 : Tree :=
  (ask 15 (leaf 5) (ask 45 (leaf 5) (leaf 3)))

def part4_2006 : Tree :=
  (ask 23 (leaf 3) (ask 44 (ask 9 (leaf 5) (leaf 3)) (ask 16 (leaf 5) (ask 170 (leaf 5) (leaf 7)))))

def part4_2007 : Tree :=
  (ask 21 (leaf 5) (ask 51 (leaf 5) (ask 1 (leaf 3) (leaf 2))))

def part4_2008 : Tree :=
  (ask 37 (leaf 3) (ask 79 (ask 9 (leaf 5) (leaf 3)) (ask 51 (leaf 5) (ask 100 (leaf 5) (leaf 7)))))

def part4_2009 : Tree :=
  (ask 9 (leaf 5) (ask 149 (ask 24 (leaf 5) (leaf 3)) (ask 100 (leaf 5) (leaf 7))))

def part4_2010 : Tree :=
  (ask 205 (leaf 5) (leaf 7))

def part4_2011 : Tree :=
  (ask 170 (ask 100 (leaf 5) (ask 205 (leaf 5) (leaf 7))) (ask 79 (ask 184 (ask 9 (leaf 5) (leaf 3)) (leaf 7)) (ask 51 (ask 86 (leaf 5) (leaf 7)) (ask 100 part4_2010 (leaf 7)))))

def part4_2012 : Tree :=
  (ask 30 (ask 65 (ask 15 (leaf 5) (ask 45 (leaf 5) part4_1986)) (ask 205 (ask 15 (leaf 5) part4_2001) (ask 100 part4_1979 part4_2002))) (ask 65 (ask 100 (ask 15 part4_2003 part4_2004) (ask 205 part4_2005 part4_2006)) (ask 16 (ask 86 part4_2007 part4_2008) (ask 44 part4_2009 part4_2011))))

def part4_2013 : Tree :=
  (ask 98 (leaf 7) (ask 133 (leaf 7) (leaf 5)))

def part4_2014 : Tree :=
  (ask 63 (ask 42 (ask 49 (ask 56 part4_2013 part4_548) (ask 84 (leaf 7) (leaf 5))) (ask 147 (leaf 7) (leaf 5))) (ask 98 (ask 133 (leaf 7) (leaf 5)) (leaf 5)))

def part4_2015 : Tree :=
  (ask 42 (ask 133 (ask 147 (leaf 7) (leaf 5)) (ask 1 (leaf 5) (leaf 3))) (leaf 5))

def part4_2016 : Tree :=
  (ask 98 (ask 42 (ask 84 (leaf 7) (leaf 5)) (leaf 5)) (ask 11 (leaf 5) (leaf 3)))

def part4_2017 : Tree :=
  (ask 14 (ask 56 (ask 63 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5))

def part4_2018 : Tree :=
  (ask 25 (leaf 5) (leaf 2))

def part4_2019 : Tree :=
  (ask 49 (ask 21 (ask 42 (ask 133 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5)) (ask 10 (leaf 5) (leaf 3)))

def part4_2020 : Tree :=
  (ask 40 (leaf 5) (leaf 3))

def part4_2021 : Tree :=
  (ask 28 (ask 21 (ask 14 (ask 112 part4_2014 part4_2015) (ask 49 part4_2016 (leaf 5))) (ask 91 (ask 42 part4_2017 part4_508) (ask 15 (leaf 5) part4_2018))) (ask 63 (ask 98 (ask 70 part4_2019 (leaf 3)) (ask 10 (leaf 5) part4_1954)) (ask 10 (leaf 5) (ask 25 (leaf 5) part4_2020))))

def part4_2022 : Tree :=
  (ask 11 (ask 4 (ask 53 (leaf 7) (leaf 5)) (ask 1 (leaf 5) (leaf 3))) (ask 17 (leaf 5) (ask 9 (leaf 3) (leaf 2))))

def part4_2023 : Tree :=
  (ask 20 (ask 50 (leaf 5) (leaf 3)) (leaf 3))

def part4_2024 : Tree :=
  (ask 65 (leaf 5) (ask 95 (leaf 5) (ask 9 (leaf 3) (leaf 2))))

def part4_2025 : Tree :=
  (ask 25 (ask 45 (leaf 5) (leaf 2)) (leaf 2))

def part4_2026 : Tree :=
  (ask 125 (leaf 5) (ask 9 (leaf 3) (leaf 2)))

def part4_2027 : Tree :=
  (ask 25 (leaf 5) (ask 45 (leaf 5) (leaf 2)))

def part4_2028 : Tree :=
  (ask 20 (leaf 5) (ask 50 (leaf 5) (leaf 3)))

def part4_2029 : Tree :=
  (ask 39 (ask 14 (leaf 5) (leaf 3)) (ask 11 (leaf 5) (ask 60 (leaf 5) (leaf 7))))

def part4_2030 : Tree :=
  (ask 18 (ask 102 (ask 207 (ask 32 part4_2022 part4_2023) (ask 15 part4_2024 part4_2025)) (ask 65 (leaf 5) (ask 95 (leaf 5) part4_2026))) (ask 95 (leaf 5) (ask 200 (ask 15 (leaf 5) part4_2027) (ask 25 part4_2028 part4_2029))))

def part4_2031 : Tree :=
  (ask 1 (ask 29 (ask 22 (leaf 7) (leaf 5)) (ask 11 (leaf 5) (leaf 3))) (ask 13 (leaf 5) (ask 9 (leaf 3) (leaf 2))))

def part4_2032 : Tree :=
  (ask 25 (ask 55 (leaf 5) (leaf 2)) (leaf 2))

def part4_2033 : Tree :=
  (ask 55 (leaf 5) (leaf 2))

def part4_2034 : Tree :=
  (ask 95 (leaf 5) (ask 1 (leaf 3) (leaf 2)))

def part4_2035 : Tree :=
  (ask 36 (ask 11 (leaf 5) (ask 9 (leaf 3) (leaf 2))) (ask 29 (leaf 5) (ask 50 (leaf 5) (leaf 7))))

def part4_2036 : Tree :=
  (ask 15 (ask 78 (ask 57 (ask 8 part4_2031 part4_2023) (ask 45 part4_2024 part4_2032)) (ask 65 (leaf 5) (ask 95 (leaf 5) part4_2026))) (ask 8 (ask 25 (ask 45 part4_2033 (leaf 2)) (leaf 2)) (ask 85 (ask 65 (leaf 5) part4_2034) (ask 92 (leaf 2) part4_2035))))

def part4_2037 : Tree :=
  (ask 21 (leaf 3) (leaf 2))

def part4_2038 : Tree :=
  (ask 15 (ask 21 (leaf 3) (leaf 2)) (leaf 2))

def part4_2039 : Tree :=
  (ask 65 (leaf 5) (ask 1 (leaf 3) (leaf 2)))

def part4_2040 : Tree :=
  (ask 21 (ask 11 (leaf 5) (leaf 3)) (ask 14 (leaf 5) (ask 77 (leaf 5) (leaf 7))))

def part4_2041 : Tree :=
  (ask 154 (ask 29 (leaf 5) (ask 1 (leaf 3) (leaf 2))) (ask 21 (leaf 5) (ask 175 (leaf 5) (leaf 7))))

def part4_2042 : Tree :=
  (ask 11 (leaf 5) (ask 26 (leaf 5) (leaf 3)))

def part4_2043 : Tree :=
  (ask 147 (leaf 3) (ask 84 (ask 14 (leaf 5) (leaf 3)) (ask 56 (leaf 5) (leaf 7))))

def part4_2044 : Tree :=
  (ask 49 (leaf 5) (ask 84 (leaf 5) (leaf 7)))

def part4_2045 : Tree :=
  (ask 175 (leaf 5) (leaf 7))

def part4_2046 : Tree :=
  (ask 28 (ask 133 (ask 8 (leaf 5) (leaf 3)) (leaf 7)) (ask 84 (ask 189 (ask 29 (leaf 5) (leaf 3)) (leaf 7)) (ask 56 (ask 91 (leaf 5) (leaf 7)) (ask 105 part4_2045 (leaf 7)))))

def part4_2047 : Tree :=
  (ask 42 (ask 63 (ask 9 (leaf 3) (ask 15 (leaf 3) part4_2037)) (ask 168 (ask 9 part4_1310 part4_2038) (ask 70 part4_2039 part4_2040))) (ask 70 (ask 105 (ask 20 part4_1369 part4_1142) (ask 133 (leaf 3) part4_2041)) (ask 21 (ask 91 part4_2042 part4_2043) (ask 14 part4_2044 part4_2046))))

def part4_2048 : Tree :=
  (ask 29 (ask 57 (leaf 7) (ask 6 (leaf 5) (leaf 3))) (ask 11 (leaf 5) (ask 13 (leaf 3) (leaf 2))))

def part4_2049 : Tree :=
  (ask 21 (leaf 5) (ask 13 (leaf 3) (leaf 2)))

def part4_2050 : Tree :=
  (ask 19 (ask 25 (leaf 3) (leaf 2)) (leaf 2))

def part4_2051 : Tree :=
  (ask 8 (ask 13 (leaf 5) (leaf 2)) (ask 15 (leaf 5) (ask 22 (leaf 5) (ask 29 (leaf 5) (leaf 7)))))

def part4_2052 : Tree :=
  (ask 1 (ask 43 (ask 120 (ask 85 part4_2048 (leaf 2)) (ask 25 (leaf 3) part4_2049)) (ask 31 (ask 61 part4_2049 (leaf 2)) (leaf 2))) (ask 36 (leaf 2) (ask 106 (ask 13 part4_2050 (leaf 2)) (ask 176 part4_889 part4_2051))))

def part4_2053 : Tree :=
  (ask 19 (leaf 3) (ask 25 (leaf 3) (leaf 2)))

def part4_2054 : Tree :=
  (ask 13 (leaf 3) (ask 11 (leaf 5) (ask 19 (leaf 3) (leaf 2))))

def part4_2055 : Tree :=
  (ask 43 (ask 29 (leaf 7) (ask 13 (leaf 3) (leaf 2))) (leaf 2))

def part4_2056 : Tree :=
  (ask 13 (leaf 3) (ask 35 (leaf 5) (ask 19 (leaf 3) (leaf 2))))

def part4_2057 : Tree :=
  (ask 50 (leaf 2) (ask 22 (ask 17 (leaf 5) (ask 13 (leaf 3) (leaf 2))) (ask 29 (leaf 5) (leaf 7))))

def part4_2058 : Tree :=
  (ask 15 (leaf 5) (ask 45 (leaf 5) (ask 1 (leaf 3) (leaf 2))))

def part4_2059 : Tree :=
  (ask 15 (ask 35 (leaf 5) (leaf 2)) (leaf 2))

def part4_2060 : Tree :=
  (ask 124 (ask 29 (leaf 5) (ask 1 (leaf 3) (leaf 2))) (ask 12 (leaf 5) (ask 26 (leaf 5) (ask 145 (leaf 5) (leaf 7)))))

def part4_2061 : Tree :=
  (ask 54 (ask 29 (leaf 5) (ask 9 (leaf 3) (leaf 2))) (ask 26 (leaf 5) (ask 117 (leaf 5) (leaf 7))))

def part4_2062 : Tree :=
  (ask 54 (leaf 5) (ask 61 (ask 6 (leaf 5) (leaf 3)) (ask 89 (leaf 5) (leaf 7))))

def part4_2063 : Tree :=
  (ask 26 (ask 61 (leaf 5) (ask 96 (leaf 5) (leaf 7))) (ask 47 (ask 117 (leaf 5) (leaf 7)) (ask 54 (ask 89 (leaf 5) (leaf 7)) (ask 61 part4_1900 part4_1884))))

def part4_2064 : Tree :=
  (ask 208 (ask 1 (ask 103 (ask 13 (leaf 3) part4_2053) (ask 61 part4_2054 part4_2055)) (ask 8 (ask 13 part4_2050 (leaf 2)) (ask 85 part4_2056 part4_2057))) (ask 40 (ask 110 (ask 25 part4_2058 part4_2059) (ask 103 (leaf 3) part4_2060)) (ask 12 (ask 47 (leaf 5) part4_2061) (ask 19 part4_2062 part4_2063))))

def part4_2065 : Tree :=
  (ask 81 (leaf 5) (ask 11 (leaf 3) (leaf 2)))

def part4_2066 : Tree :=
  (ask 1 (leaf 5) (ask 31 (leaf 5) (ask 17 (leaf 3) (leaf 2))))

def part4_2067 : Tree :=
  (ask 1 (ask 21 (leaf 5) (leaf 2)) (leaf 2))

def part4_2068 : Tree :=
  (ask 110 (ask 25 (leaf 5) (ask 11 (leaf 3) (leaf 2))) (ask 19 (leaf 5) (ask 96 (leaf 5) (leaf 7))))

def part4_2069 : Tree :=
  (ask 40 (ask 15 (leaf 5) (leaf 2)) (ask 19 (leaf 5) (ask 33 (leaf 5) (ask 61 (leaf 5) (leaf 7)))))

def part4_2070 : Tree :=
  (ask 12 (leaf 2) (ask 54 (ask 9 (leaf 5) (leaf 2)) (ask 61 (leaf 5) (ask 110 (leaf 5) (leaf 7)))))

def part4_2071 : Tree :=
  (ask 19 (leaf 5) (ask 96 (ask 1 (leaf 5) (ask 9 (leaf 3) (leaf 2))) (ask 89 (leaf 5) (leaf 7))))

def part4_2072 : Tree :=
  (ask 145 (leaf 5) (leaf 7))

def part4_2073 : Tree :=
  (ask 61 (ask 96 (leaf 5) (ask 166 (leaf 5) (leaf 7))) (ask 19 (ask 89 (leaf 5) (leaf 7)) (ask 96 (ask 166 (leaf 5) (leaf 7)) (ask 110 part4_2072 (leaf 7)))))

def part4_2074 : Tree :=
  (ask 131 (ask 61 (ask 21 (leaf 5) (ask 51 (leaf 5) part4_2065)) (ask 166 (ask 11 part4_2066 part4_2067) (ask 47 (leaf 3) part4_2068))) (ask 68 (ask 12 (leaf 2) (ask 152 part4_889 part4_2069)) (ask 40 (ask 145 part4_1380 part4_2070) (ask 54 part4_2071 part4_2073))))

def part4_2075 : Tree :=
  (ask 45 (leaf 5) (ask 105 (leaf 5) (ask 1 (leaf 3) (leaf 2))))

def part4_2076 : Tree :=
  (ask 54 (ask 9 (leaf 5) (leaf 2)) (ask 2 (leaf 7) (ask 30 (leaf 5) (leaf 7))))

def part4_2077 : Tree :=
  (ask 14 (leaf 5) (ask 29 (leaf 5) (leaf 3)))

def part4_2078 : Tree :=
  (ask 187 (leaf 3) (ask 124 (ask 14 (leaf 5) (leaf 3)) (ask 145 (leaf 5) (leaf 7))))

def part4_2079 : Tree :=
  (ask 180 (leaf 5) (ask 187 (leaf 3) (ask 2 (leaf 7) (ask 30 (leaf 5) (leaf 7)))))

def part4_2080 : Tree :=
  (ask 1 (leaf 7) (ask 15 (leaf 5) (leaf 7)))

def part4_2081 : Tree :=
  (ask 54 (ask 159 (ask 14 (leaf 5) (leaf 3)) (ask 12 (leaf 2) (leaf 7))) (ask 33 (ask 68 (leaf 5) (leaf 7)) (ask 61 (ask 96 (leaf 5) (leaf 7)) (ask 180 part4_2080 (leaf 7)))))

def part4_2082 : Tree :=
  (ask 54 (leaf 5) (ask 124 (leaf 5) (leaf 7)))

def part4_2083 : Tree :=
  (ask 33 (ask 138 (ask 8 (leaf 5) (leaf 3)) (leaf 7)) (ask 61 (ask 166 (ask 11 (leaf 5) (leaf 3)) (leaf 7)) (ask 54 (ask 124 (leaf 5) (leaf 7)) (ask 110 part4_2072 (leaf 7)))))

def part4_2084 : Tree :=
  (ask 96 (ask 13 (leaf 7) (ask 118 (leaf 7) (ask 1 (leaf 5) (leaf 3)))) (leaf 7))

def part4_2085 : Tree :=
  (ask 201 (ask 61 (ask 1 (leaf 5) (ask 16 (leaf 5) (leaf 3))) (ask 12 (leaf 3) (ask 96 part4_472 (leaf 7)))) (ask 54 (ask 159 (ask 4 (leaf 5) (leaf 3)) (ask 12 (leaf 2) (leaf 7))) (ask 33 (ask 68 (leaf 5) (leaf 7)) (ask 61 part4_1900 part4_1884))))

def part4_2086 : Tree :=
  (ask 180 (leaf 5) (leaf 7))

def part4_2087 : Tree :=
  (ask 145 (ask 110 (leaf 5) (ask 180 (leaf 5) (leaf 7))) (ask 68 (ask 173 (ask 13 (leaf 5) (leaf 3)) (leaf 7)) (ask 54 (ask 89 (leaf 5) (leaf 7)) (ask 110 part4_2086 (leaf 7)))))

def part4_2088 : Tree :=
  (ask 159 (leaf 5) (leaf 7))

def part4_2089 : Tree :=
  (ask 117 (leaf 5) (leaf 7))

def part4_2090 : Tree :=
  (ask 145 (ask 180 (leaf 5) (leaf 7)) (leaf 7))

def part4_2091 : Tree :=
  (ask 9 (ask 89 (ask 124 (leaf 5) (leaf 7)) (leaf 7)) (ask 16 (ask 61 (ask 96 (leaf 5) (leaf 7)) (leaf 7)) (ask 33 (ask 68 part4_1892 (leaf 7)) (ask 110 part4_2090 (leaf 7)))))

def part4_2092 : Tree :=
  (ask 48 (ask 68 (ask 33 (leaf 5) (ask 103 (leaf 5) (leaf 7))) (ask 69 (ask 54 part4_1488 (leaf 7)) (ask 33 part4_1892 (leaf 7)))) (ask 54 (ask 89 (ask 124 (leaf 5) part4_2088) (ask 124 part4_2088 (leaf 7))) (ask 12 (ask 47 part4_2089 (leaf 7)) (ask 2 (leaf 7) part4_2091))))

def part4_2093 : Tree :=
  (ask 40 (ask 110 (ask 145 (ask 15 (leaf 5) part4_2075) (ask 180 part4_1979 part4_2076)) (ask 19 (ask 54 part4_2077 part4_2078) (ask 145 part4_2079 part4_2081))) (ask 19 (ask 89 (ask 54 (leaf 5) part4_1917) (ask 194 part4_2082 part4_2083)) (ask 6 (ask 97 part4_2084 part4_2085) (ask 20 part4_2087 part4_2092))))

def part4_2094 : Tree :=
  (ask 5 (ask 33 (ask 82 (ask 19 part4_1939 part4_1949) (ask 187 part4_1957 part4_1968)) (ask 2 (ask 198 part4_1983 part4_1995) (ask 135 part4_2000 part4_2012))) (ask 75 (ask 35 (ask 77 part4_2021 part4_2030) (ask 140 part4_2036 part4_2047)) (ask 82 (ask 68 part4_2052 part4_2064) (ask 26 part4_2074 part4_2093))))

def part4_2095 : Tree :=
  (ask 96 (ask 61 (ask 54 (ask 68 part4_341 part4_77) (ask 89 (leaf 7) (leaf 5))) (ask 166 (leaf 7) (ask 4 (leaf 5) (leaf 3)))) (ask 26 (ask 61 (leaf 7) (leaf 5)) (leaf 5)))

def part4_2096 : Tree :=
  (ask 82 (ask 96 (ask 117 (leaf 7) (leaf 5)) (ask 9 (leaf 5) (leaf 3))) (leaf 5))

def part4_2097 : Tree :=
  (ask 54 (ask 12 (ask 26 (ask 68 (leaf 7) (leaf 5)) (leaf 5)) (ask 9 (leaf 5) (leaf 3))) (leaf 3))

def part4_2098 : Tree :=
  (ask 15 (leaf 5) (ask 9 (leaf 5) (ask 11 (leaf 3) (leaf 2))))

def part4_2099 : Tree :=
  (ask 33 (ask 61 (ask 54 (leaf 7) (leaf 5)) (ask 13 (leaf 5) (leaf 3))) (ask 27 (leaf 5) (ask 11 (leaf 3) (leaf 2))))

def part4_2100 : Tree :=
  (ask 25 (leaf 5) (ask 55 (leaf 5) (ask 11 (leaf 3) (leaf 2))))

def part4_2101 : Tree :=
  (ask 19 (ask 12 (ask 26 (ask 33 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5)) (ask 15 (leaf 5) (leaf 2)))

def part4_2102 : Tree :=
  (ask 47 (ask 19 (ask 33 (ask 12 part4_2095 part4_2096) (ask 103 part4_2097 part4_2098)) (ask 89 (ask 82 part4_2099 part4_1803) (ask 35 part4_2100 part4_1977))) (ask 75 (ask 82 (ask 117 part4_2101 part4_1979) (ask 25 (leaf 5) part4_1959)) (ask 35 (ask 65 part4_1976 part4_1977) (ask 15 part4_2025 (leaf 2)))))

def part4_2103 : Tree :=
  (ask 32 (ask 21 (ask 28 (ask 67 (leaf 7) (leaf 5)) (ask 1 (leaf 5) (leaf 3))) (ask 9 (leaf 5) (ask 11 (leaf 3) (leaf 2)))) (leaf 5))

def part4_2104 : Tree :=
  (ask 11 (ask 17 (leaf 3) (ask 1 (leaf 5) (ask 23 (leaf 3) (leaf 2)))) (ask 29 (ask 19 (leaf 5) (ask 17 (leaf 3) (leaf 2))) (leaf 2)))

def part4_2105 : Tree :=
  (ask 65 (ask 19 (leaf 5) (ask 11 (leaf 3) (leaf 2))) (leaf 2))

def part4_2106 : Tree :=
  (ask 65 (ask 25 (leaf 5) (ask 55 (leaf 5) (ask 11 (leaf 3) (leaf 2)))) (ask 15 (ask 25 (leaf 5) (leaf 2)) (leaf 2)))

def part4_2107 : Tree :=
  (ask 137 (leaf 3) (ask 95 (ask 25 (leaf 5) (leaf 3)) (ask 21 (leaf 7) (leaf 2))))

def part4_2108 : Tree :=
  (ask 47 (leaf 3) (ask 25 (leaf 5) (ask 11 (leaf 3) (leaf 2))))

def part4_2109 : Tree :=
  (ask 23 (ask 29 (leaf 3) (leaf 2)) (leaf 2))

def part4_2110 : Tree :=
  (ask 53 (ask 13 (leaf 5) (ask 11 (leaf 3) (leaf 2))) (leaf 2))

def part4_2111 : Tree :=
  (ask 17 (leaf 3) (ask 19 (leaf 5) (ask 11 (leaf 3) (leaf 2))))

def part4_2112 : Tree :=
  (ask 154 (leaf 2) (ask 56 (ask 1 (leaf 5) (ask 11 (leaf 3) (leaf 2))) (ask 105 (ask 25 (leaf 5) (leaf 3)) (leaf 7))))

def part4_2113 : Tree :=
  (ask 35 (ask 4 (ask 95 (ask 175 part4_2103 part4_2104) (ask 29 part4_2105 (leaf 2))) (ask 70 (ask 130 part4_2106 part4_2107) (ask 17 (leaf 3) part4_2108))) (ask 112 (ask 11 (ask 17 part4_2109 (leaf 2)) (leaf 2)) (ask 28 (ask 23 part4_2110 (leaf 2)) (ask 119 part4_2111 part4_2112))))

def part4_2114 : Tree :=
  (ask 29 (ask 8 (ask 22 (leaf 7) (leaf 5)) (leaf 5)) (ask 25 (leaf 5) (leaf 2)))

def part4_2115 : Tree :=
  (ask 11 (ask 21 (leaf 5) (leaf 2)) (leaf 2))

def part4_2116 : Tree :=
  (ask 13 (ask 17 (leaf 3) (leaf 2)) (leaf 2))

def part4_2117 : Tree :=
  (ask 25 (ask 31 (leaf 3) (leaf 2)) (leaf 2))

def part4_2118 : Tree :=
  (ask 15 (ask 21 (ask 27 (leaf 3) (leaf 2)) (leaf 2)) (leaf 2))

def part4_2119 : Tree :=
  (ask 11 (ask 17 (ask 23 (leaf 3) (leaf 2)) (leaf 2)) (leaf 2))

def part4_2120 : Tree :=
  (ask 8 (ask 13 (ask 23 (leaf 5) (leaf 2)) (leaf 2)) (ask 22 (ask 17 (leaf 5) (leaf 2)) (ask 15 (leaf 5) (ask 29 (leaf 5) (leaf 7)))))

def part4_2121 : Tree :=
  (ask 1 (ask 71 (ask 141 (ask 15 part4_2114 part4_2115) (ask 11 part4_2116 (leaf 2))) (ask 13 (ask 19 part4_2117 (leaf 2)) (leaf 2))) (ask 106 (leaf 2) (ask 36 (ask 9 part4_2118 (leaf 2)) (ask 176 part4_2119 part4_2120))))

def part4_2122 : Tree :=
  (ask 75 (ask 25 (leaf 5) (ask 9 (leaf 3) (leaf 2))) (leaf 2))

def part4_2123 : Tree :=
  (ask 39 (ask 19 (leaf 5) (ask 15 (leaf 3) (leaf 2))) (leaf 2))

def part4_2124 : Tree :=
  (ask 9 (leaf 3) (ask 13 (leaf 5) (ask 15 (leaf 3) (leaf 2))))

def part4_2125 : Tree :=
  (ask 208 (leaf 2) (ask 26 (ask 23 (leaf 3) (ask 1 (leaf 5) (leaf 2))) (ask 54 (leaf 3) (leaf 7))))

def part4_2126 : Tree :=
  (ask 65 (ask 15 (leaf 5) (ask 11 (leaf 3) (leaf 2))) (leaf 2))

def part4_2127 : Tree :=
  (ask 26 (ask 1 (leaf 5) (leaf 2)) (ask 19 (leaf 5) (ask 33 (leaf 5) (ask 75 (leaf 5) (leaf 7)))))

def part4_2128 : Tree :=
  (ask 11 (ask 1 (leaf 5) (ask 31 (leaf 5) (ask 17 (leaf 3) (leaf 2)))) (ask 1 (ask 21 (leaf 5) (leaf 2)) (leaf 2)))

def part4_2129 : Tree :=
  (ask 47 (leaf 3) (ask 68 (ask 13 (leaf 5) (ask 11 (leaf 3) (leaf 2))) (ask 19 (leaf 5) (ask 61 (leaf 5) (leaf 7)))))

def part4_2130 : Tree :=
  (ask 19 (leaf 5) (ask 138 (ask 13 (leaf 5) (ask 9 (leaf 3) (leaf 2))) (ask 89 (leaf 5) (leaf 7))))

def part4_2131 : Tree :=
  (ask 75 (ask 110 (leaf 5) (leaf 7)) (leaf 7))

def part4_2132 : Tree :=
  (ask 103 (ask 33 (leaf 5) (ask 68 (leaf 5) (leaf 7))) (ask 68 (ask 173 (ask 13 (leaf 5) (leaf 3)) (leaf 7)) (ask 19 (ask 89 (leaf 5) (leaf 7)) (ask 61 part4_1900 part4_2131))))

def part4_2133 : Tree :=
  (ask 12 (ask 40 (ask 15 (ask 45 part4_2122 (leaf 2)) (leaf 2)) (ask 124 (ask 9 part4_2123 (leaf 2)) (ask 33 part4_2124 part4_2125))) (ask 40 (ask 152 (ask 35 part4_2126 (leaf 2)) (ask 110 part4_1979 part4_2127)) (ask 26 (ask 166 part4_2128 part4_2129) (ask 54 part4_2130 part4_2132))))

def part4_2134 : Tree :=
  (ask 43 (ask 26 (ask 8 (ask 19 part4_214 (leaf 5)) (leaf 5)) (ask 5 (leaf 5) (leaf 3))) (ask 25 (leaf 5) (ask 55 (leaf 5) (ask 9 (leaf 3) (leaf 2)))))

def part4_2135 : Tree :=
  (ask 9 (ask 33 (leaf 3) (ask 19 (leaf 5) (ask 21 (leaf 3) (leaf 2)))) (ask 75 (ask 25 (leaf 5) (ask 21 (leaf 3) (leaf 2))) (leaf 2)))

def part4_2136 : Tree :=
  (ask 5 (ask 33 (leaf 7) (ask 25 (leaf 5) (leaf 2))) (leaf 2))

def part4_2137 : Tree :=
  (ask 68 (leaf 2) (ask 26 (ask 1 (leaf 5) (leaf 2)) (ask 19 (leaf 5) (ask 40 (leaf 5) (leaf 7)))))

def part4_2138 : Tree :=
  (ask 12 (ask 15 (ask 78 (ask 145 part4_2134 part4_2135) (ask 25 (leaf 5) part4_1959)) (ask 75 (ask 208 part4_2136 part4_1769) (ask 5 part4_1379 (leaf 2)))) (ask 145 (ask 5 (leaf 5) (ask 15 (leaf 5) part4_1378)) (ask 5 (ask 25 (leaf 5) part4_1980) (ask 75 part4_1769 part4_2137))))

def part4_2139 : Tree :=
  (ask 20 (leaf 5) (ask 35 (leaf 5) (leaf 3)))

def part4_2140 : Tree :=
  (ask 4 (leaf 5) (ask 11 (leaf 5) (ask 60 (leaf 5) (leaf 7))))

def part4_2141 : Tree :=
  (ask 63 (leaf 3) (ask 17 (leaf 5) (ask 9 (leaf 3) (leaf 2))))

def part4_2142 : Tree :=
  (ask 33 (leaf 3) (ask 29 (leaf 5) (ask 9 (leaf 3) (leaf 2))))

def part4_2143 : Tree :=
  (ask 122 (leaf 2) (ask 66 (ask 11 (leaf 5) (ask 9 (leaf 3) (leaf 2))) (ask 150 (leaf 5) (leaf 7))))

def part4_2144 : Tree :=
  (ask 29 (leaf 5) (ask 59 (leaf 5) (ask 9 (leaf 3) (leaf 2))))

def part4_2145 : Tree :=
  (ask 87 (leaf 3) (ask 66 (ask 11 (leaf 5) (leaf 3)) (ask 59 (leaf 5) (ask 150 (leaf 5) (leaf 7)))))

def part4_2146 : Tree :=
  (ask 101 (leaf 5) (ask 136 (ask 11 (leaf 5) (leaf 3)) (ask 150 (leaf 5) (leaf 7))))

def part4_2147 : Tree :=
  (ask 15 (ask 6 (leaf 7) (ask 20 (leaf 5) (leaf 7))) (leaf 7))

def part4_2148 : Tree :=
  (ask 150 (ask 6 (ask 62 (leaf 7) (ask 5 (leaf 5) (leaf 3))) (ask 20 (leaf 5) (ask 55 (leaf 5) (leaf 7)))) (ask 59 (ask 94 (leaf 5) (leaf 7)) (ask 66 (ask 101 (leaf 5) (leaf 7)) (ask 1 (leaf 7) part4_2147))))

def part4_2149 : Tree :=
  (ask 185 (ask 150 (ask 18 (ask 20 part4_1769 part4_1624) (ask 5 (leaf 5) part4_2139)) (ask 18 (ask 32 (leaf 7) part4_604) (ask 25 (leaf 5) part4_2140))) (ask 192 (ask 87 (ask 33 (leaf 3) part4_2141) (ask 129 part4_2142 part4_2143)) (ask 24 (ask 94 part4_2144 part4_2145) (ask 31 part4_2146 part4_2148))))

def part4_2150 : Tree :=
  (ask 24 (ask 9 (leaf 5) (leaf 2)) (ask 17 (leaf 5) (ask 31 (leaf 5) (leaf 7))))

def part4_2151 : Tree :=
  (ask 49 (ask 9 (leaf 5) (ask 1 (leaf 3) (leaf 2))) (leaf 2))

def part4_2152 : Tree :=
  (ask 9 (ask 19 (leaf 5) (ask 29 (leaf 5) (leaf 2))) (ask 19 (ask 29 (leaf 5) (leaf 2)) (leaf 2)))

def part4_2153 : Tree :=
  (ask 66 (ask 1 (leaf 5) (leaf 2)) (ask 17 (leaf 5) (ask 59 (leaf 5) (ask 80 (leaf 5) (leaf 7)))))

def part4_2154 : Tree :=
  (ask 1 (ask 21 (leaf 5) (ask 51 (leaf 5) (ask 13 (leaf 3) (leaf 2)))) (ask 11 (ask 21 (leaf 5) (leaf 2)) (leaf 2)))

def part4_2155 : Tree :=
  (ask 73 (leaf 3) (ask 31 (ask 6 (leaf 5) (leaf 3)) (ask 80 (ask 5 (leaf 5) (leaf 2)) (ask 17 (leaf 5) (leaf 7)))))

def part4_2156 : Tree :=
  (ask 185 (ask 15 (leaf 5) (ask 30 (leaf 5) (leaf 3))) (ask 122 (ask 17 (leaf 5) (leaf 2)) (ask 150 (leaf 5) (leaf 7))))

def part4_2157 : Tree :=
  (ask 94 (leaf 5) (leaf 7))

def part4_2158 : Tree :=
  (ask 150 (ask 185 (leaf 5) (leaf 7)) (leaf 7))

def part4_2159 : Tree :=
  (ask 87 (ask 17 (leaf 5) (ask 122 (leaf 5) (leaf 7))) (ask 31 (ask 66 (leaf 5) (ask 73 (leaf 3) (leaf 7))) (ask 17 (ask 122 (leaf 5) (leaf 7)) (ask 59 part4_2157 part4_2158))))

def part4_2160 : Tree :=
  (ask 108 (ask 178 (ask 1 (ask 13 part4_2050 (leaf 2)) (leaf 2)) (ask 80 (ask 5 part4_1977 (leaf 2)) (ask 150 part4_892 part4_2150))) (ask 24 (ask 178 (ask 19 part4_2151 (leaf 2)) (ask 94 part4_2152 part4_2153)) (ask 136 (ask 66 part4_2154 part4_2155) (ask 80 part4_2156 part4_2159))))

def part4_2161 : Tree :=
  (ask 49 (leaf 5) (ask 79 (leaf 5) (ask 9 (leaf 3) (leaf 2))))

def part4_2162 : Tree :=
  (ask 9 (ask 29 (leaf 5) (ask 89 (leaf 5) (ask 15 (leaf 3) (leaf 2)))) (ask 19 (ask 29 (leaf 5) (leaf 2)) (leaf 2)))

def part4_2163 : Tree :=
  (ask 87 (leaf 3) (ask 66 (ask 1 (leaf 5) (ask 9 (leaf 3) (leaf 2))) (ask 80 (leaf 5) (ask 164 (leaf 5) (leaf 7)))))

def part4_2164 : Tree :=
  (ask 122 (leaf 2) (ask 66 (ask 1 (leaf 5) (ask 9 (leaf 3) (leaf 2))) (ask 59 (leaf 5) (ask 80 (leaf 5) (leaf 7)))))

def part4_2165 : Tree :=
  (ask 150 (leaf 5) (leaf 7))

def part4_2166 : Tree :=
  (ask 185 (ask 15 (leaf 5) (ask 75 (leaf 5) (ask 5 (leaf 3) (leaf 2)))) (ask 178 (leaf 2) (ask 66 (ask 1 (leaf 5) (leaf 2)) (ask 59 (leaf 5) part4_2165))))

def part4_2167 : Tree :=
  (ask 164 (leaf 5) (leaf 7))

def part4_2168 : Tree :=
  (ask 66 (ask 31 (leaf 5) (ask 94 (ask 9 (leaf 5) (leaf 2)) (ask 101 (leaf 5) (leaf 7)))) (ask 59 (ask 94 (leaf 5) (ask 164 (leaf 5) (leaf 7))) (ask 31 (ask 101 (leaf 5) (leaf 7)) (ask 94 part4_2167 part4_2158))))

def part4_2169 : Tree :=
  (ask 25 (leaf 5) (ask 55 (leaf 5) (ask 85 (leaf 5) (ask 5 (leaf 3) (leaf 2)))))

def part4_2170 : Tree :=
  (ask 101 (ask 2 (ask 6 (ask 15 (leaf 5) (leaf 3)) (leaf 3)) (ask 17 (ask 6 (leaf 5) (leaf 3)) (leaf 5))) (ask 11 (ask 18 (leaf 7) (ask 15 (leaf 5) (leaf 3))) (ask 25 (leaf 5) (ask 60 (leaf 5) (leaf 7)))))

def part4_2171 : Tree :=
  (ask 31 (ask 1 (leaf 5) (ask 11 (leaf 5) (leaf 2))) (ask 108 (leaf 2) (ask 136 (ask 1 (leaf 5) (leaf 2)) (ask 150 (leaf 5) (leaf 7)))))

def part4_2172 : Tree :=
  (ask 150 (ask 4 (ask 53 (leaf 7) (ask 5 (leaf 5) (leaf 2))) (ask 25 (leaf 5) (ask 60 (leaf 5) (leaf 7)))) (ask 59 (ask 164 (ask 9 (leaf 5) (leaf 3)) (leaf 7)) (ask 31 (ask 101 (leaf 5) (leaf 7)) (ask 1 (leaf 7) part4_2147))))

def part4_2173 : Tree :=
  (ask 101 (leaf 5) (ask 136 (leaf 5) (ask 171 (leaf 5) (leaf 7))))

def part4_2174 : Tree :=
  (ask 185 (leaf 5) (leaf 7))

def part4_2175 : Tree :=
  (ask 171 (ask 101 (leaf 5) (ask 136 (leaf 5) (leaf 7))) (ask 94 (ask 199 (ask 9 (leaf 5) (leaf 3)) (leaf 7)) (ask 101 (ask 136 (leaf 5) (leaf 7)) (ask 150 part4_2174 (leaf 7)))))

def part4_2176 : Tree :=
  (ask 94 (leaf 2) (leaf 7))

def part4_2177 : Tree :=
  (ask 13 (ask 66 (ask 27 (leaf 7) (ask 62 (leaf 7) (leaf 5))) (leaf 7)) (ask 101 (ask 66 (leaf 5) (ask 136 (leaf 5) (leaf 7))) (ask 66 (ask 171 part4_472 part4_2176) (ask 59 part4_2157 part4_2158))))

def part4_2178 : Tree :=
  (ask 15 (leaf 5) (leaf 7))

def part4_2179 : Tree :=
  (ask 129 (leaf 5) (leaf 7))

def part4_2180 : Tree :=
  (ask 122 (leaf 5) (leaf 7))

def part4_2181 : Tree :=
  (ask 143 (leaf 5) (leaf 7))

def part4_2182 : Tree :=
  (ask 185 (ask 30 (leaf 5) (leaf 7)) (leaf 7))

def part4_2183 : Tree :=
  (ask 9 (ask 59 (ask 94 (leaf 5) (leaf 7)) (leaf 7)) (ask 16 (ask 66 (ask 101 (leaf 5) (leaf 7)) (leaf 7)) (ask 73 (ask 108 part4_2181 (leaf 7)) (ask 150 part4_2182 (leaf 7)))))

def part4_2184 : Tree :=
  (ask 20 (ask 150 (ask 185 (leaf 5) (ask 1 (leaf 7) part4_2178)) (ask 59 (ask 164 part4_387 (leaf 7)) (ask 185 part4_2080 (leaf 7)))) (ask 34 (ask 59 (ask 94 (leaf 5) part4_2179) (ask 94 part4_2179 (leaf 7))) (ask 17 (ask 87 part4_2180 (leaf 7)) (ask 2 (leaf 7) part4_2183))))

def part4_2185 : Tree :=
  (ask 24 (ask 129 (ask 59 (ask 19 (leaf 5) part4_2161) (ask 94 part4_2162 part4_2163)) (ask 108 (ask 178 (leaf 2) part4_2164) (ask 80 part4_2166 part4_2168))) (ask 80 (ask 185 (ask 150 part4_2169 part4_2170) (ask 66 part4_2171 part4_2172)) (ask 31 (ask 66 part4_2173 part4_2175) (ask 6 part4_2177 part4_2184))))

def part4_2186 : Tree :=
  (ask 22 (ask 1 (ask 15 (ask 43 (leaf 7) (leaf 5)) (leaf 5)) (ask 37 (leaf 5) (ask 5 (leaf 3) (leaf 2)))) (ask 4 (ask 19 (leaf 5) (leaf 3)) (leaf 3)))

def part4_2187 : Tree :=
  (ask 9 (ask 19 (leaf 5) (ask 49 (leaf 5) (ask 5 (leaf 3) (leaf 2)))) (ask 19 (ask 39 (leaf 5) (leaf 2)) (leaf 2)))

def part4_2188 : Tree :=
  (ask 49 (leaf 5) (ask 79 (leaf 5) (ask 5 (leaf 3) (leaf 2))))

def part4_2189 : Tree :=
  (ask 79 (leaf 5) (ask 109 (leaf 5) (ask 9 (leaf 3) (leaf 2))))

def part4_2190 : Tree :=
  (ask 19 (ask 12 (ask 40 (leaf 7) (ask 4 (leaf 5) (leaf 3))) (leaf 5)) (ask 5 (leaf 3) (ask 15 (ask 1 (leaf 7) (leaf 3)) (ask 9 (leaf 5) (leaf 2)))))

def part4_2191 : Tree :=
  (ask 4 (leaf 5) (ask 19 (leaf 5) (ask 34 (leaf 5) (leaf 3))))

def part4_2192 : Tree :=
  (ask 19 (ask 49 (leaf 5) (ask 79 (leaf 5) (ask 9 (leaf 3) (leaf 2)))) (ask 11 (ask 5 (leaf 3) (ask 1 (leaf 5) part4_791)) (ask 9 (ask 49 (leaf 5) part4_784) (leaf 2))))

def part4_2193 : Tree :=
  (ask 34 (ask 5 (leaf 3) (ask 19 (leaf 5) (ask 9 (leaf 3) (leaf 2)))) (leaf 3))

def part4_2194 : Tree :=
  (ask 178 (leaf 2) (ask 129 (ask 4 (leaf 5) (leaf 3)) (ask 1 (leaf 7) (leaf 2))))

def part4_2195 : Tree :=
  (ask 87 (ask 1 (ask 22 (leaf 7) (leaf 3)) (leaf 3)) (ask 127 (leaf 7) (ask 129 (ask 4 (leaf 5) (leaf 3)) (ask 1 (leaf 7) (leaf 2)))))

def part4_2196 : Tree :=
  (ask 129 (ask 19 (leaf 5) (ask 49 (leaf 5) (ask 9 (leaf 3) (leaf 2)))) (ask 178 (leaf 2) (ask 164 (ask 19 (leaf 5) part4_784) (ask 31 (leaf 5) (leaf 7)))))

def part4_2197 : Tree :=
  (ask 199 (ask 8 (ask 120 (ask 57 part4_2186 part4_2187) (ask 19 (leaf 5) part4_2188)) (ask 19 (leaf 5) (ask 49 (leaf 5) part4_2189))) (ask 59 (ask 169 (ask 8 part4_2190 part4_2191) (ask 4 part4_2192 part4_2193)) (ask 52 (ask 99 part4_2194 (leaf 2)) (ask 15 part4_2195 part4_2196))))

def part4_2198 : Tree :=
  (ask 69 (ask 19 (leaf 5) (ask 15 (leaf 3) (leaf 2))) (leaf 2))

def part4_2199 : Tree :=
  (ask 5 (ask 9 (ask 11 (leaf 3) (leaf 2)) (leaf 2)) (leaf 2))

def part4_2200 : Tree :=
  (ask 16 (ask 9 (ask 1 (leaf 5) (ask 5 (leaf 3) (leaf 2))) (leaf 2)) (ask 4 (ask 19 (leaf 5) (ask 5 (leaf 3) (leaf 2))) (leaf 3)))

def part4_2201 : Tree :=
  (ask 27 (ask 4 (ask 19 (leaf 5) (leaf 3)) (leaf 3)) (ask 19 (leaf 5) (ask 49 (leaf 5) (ask 9 (leaf 3) (leaf 2)))))

def part4_2202 : Tree :=
  (ask 80 (leaf 2) (ask 66 (ask 1 (leaf 5) (ask 9 (leaf 3) (leaf 2))) (ask 38 (leaf 5) (ask 59 (leaf 5) (leaf 7)))))

def part4_2203 : Tree :=
  (ask 27 (leaf 3) (leaf 2))

def part4_2204 : Tree :=
  (ask 15 (leaf 3) (leaf 2))

def part4_2205 : Tree :=
  (ask 59 (ask 19 (leaf 5) (ask 49 (leaf 5) (ask 15 (leaf 3) (leaf 2)))) (ask 21 (ask 15 (leaf 3) (ask 11 (leaf 5) part4_2203)) (ask 39 (ask 89 (leaf 5) part4_2204) (leaf 2))))

def part4_2206 : Tree :=
  (ask 39 (ask 69 (ask 59 (leaf 5) (ask 15 (leaf 3) (leaf 2))) (leaf 2)) (leaf 2))

def part4_2207 : Tree :=
  (ask 9 (leaf 5) (ask 19 (leaf 5) (ask 39 (leaf 5) (leaf 2))))

def part4_2208 : Tree :=
  (ask 99 (ask 89 (leaf 5) (ask 119 (leaf 5) (ask 9 (leaf 3) (leaf 2)))) (ask 148 (leaf 2) (ask 36 (ask 1 (leaf 5) (leaf 2)) (ask 134 (leaf 5) (leaf 7)))))

def part4_2209 : Tree :=
  (ask 57 (leaf 3) (ask 36 (ask 1 (leaf 5) (ask 9 (leaf 3) (leaf 2))) (ask 50 (leaf 5) (ask 99 (leaf 5) (leaf 7)))))

def part4_2210 : Tree :=
  (ask 99 (leaf 5) (leaf 7))

def part4_2211 : Tree :=
  (ask 33 (ask 57 (ask 19 (ask 5 (leaf 7) (leaf 3)) (leaf 3)) (ask 19 (leaf 7) (ask 61 (leaf 7) part4_791))) (ask 148 (leaf 2) (ask 36 (ask 1 (leaf 5) part4_791) (ask 22 (leaf 5) part4_2210))))

def part4_2212 : Tree :=
  (ask 71 (leaf 5) (leaf 7))

def part4_2213 : Tree :=
  (ask 36 (ask 1 (leaf 5) (ask 204 (ask 19 (leaf 5) part4_791) (ask 71 (leaf 5) (leaf 7)))) (ask 99 (ask 134 (leaf 5) (ask 169 (leaf 5) (leaf 7))) (ask 19 (ask 134 (leaf 5) (leaf 7)) (ask 1 part4_2212 (leaf 7)))))

def part4_2214 : Tree :=
  (ask 8 (ask 52 (ask 9 (ask 39 part4_2198 (leaf 2)) (leaf 2)) (ask 122 (ask 22 part4_2199 part4_2200) (ask 129 part4_2201 part4_2202))) (ask 64 (ask 78 (ask 9 part4_2205 part4_2206) (ask 59 part4_2207 part4_2208)) (ask 15 (ask 183 (leaf 3) part4_2209) (ask 12 part4_2211 part4_2213))))

def part4_2215 : Tree :=
  (ask 17 (ask 22 (leaf 5) (leaf 3)) (ask 129 (ask 4 (leaf 5) (leaf 3)) (ask 80 (leaf 5) (leaf 7))))

def part4_2216 : Tree :=
  (ask 57 (leaf 3) (ask 19 (leaf 5) (ask 9 (leaf 3) (leaf 2))))

def part4_2217 : Tree :=
  (ask 27 (leaf 3) (ask 1 (leaf 5) (ask 9 (leaf 3) (leaf 2))))

def part4_2218 : Tree :=
  (ask 52 (leaf 2) (ask 38 (ask 13 (leaf 5) (ask 5 (leaf 3) (leaf 2))) (ask 150 (ask 25 (leaf 5) (leaf 3)) (leaf 7))))

def part4_2219 : Tree :=
  (ask 1 (ask 16 (leaf 5) (ask 31 (leaf 5) (leaf 3))) (ask 16 (ask 31 (leaf 5) (leaf 3)) (leaf 3)))

def part4_2220 : Tree :=
  (ask 192 (ask 9 (leaf 3) (ask 15 (leaf 3) (leaf 2))) (ask 129 (ask 4 (leaf 5) (leaf 3)) (ask 31 (leaf 5) (ask 80 (leaf 5) (leaf 7)))))

def part4_2221 : Tree :=
  (ask 129 (ask 4 (leaf 5) (ask 19 (leaf 5) (leaf 3))) (ask 17 (leaf 3) (ask 80 (ask 25 (leaf 5) (leaf 3)) (ask 164 (leaf 5) (leaf 7)))))

def part4_2222 : Tree :=
  (ask 80 (ask 150 (leaf 5) (ask 185 (ask 25 (leaf 5) (leaf 3)) (leaf 7))) (ask 129 (ask 199 (leaf 5) (ask 150 (leaf 3) (leaf 7))) (ask 31 (ask 101 (leaf 5) (leaf 7)) (ask 150 part4_2174 (leaf 7)))))

def part4_2223 : Tree :=
  (ask 87 (ask 108 (ask 9 (leaf 3) (ask 15 (leaf 3) part4_1712)) (ask 66 (ask 1 part4_1705 (leaf 3)) (ask 171 (leaf 3) part4_2215))) (ask 108 (ask 129 (ask 27 (leaf 3) part4_2216) (ask 171 part4_2217 part4_2218)) (ask 66 (ask 101 part4_2219 part4_2220) (ask 59 part4_2221 part4_2222))))

def part4_2224 : Tree :=
  (ask 19 (leaf 5) (leaf 2))

def part4_2225 : Tree :=
  (ask 11 (leaf 5) (leaf 2))

def part4_2226 : Tree :=
  (ask 1 (ask 31 (leaf 5) (ask 61 (leaf 5) (ask 9 (leaf 3) (leaf 2)))) (ask 9 (ask 15 (leaf 3) (ask 75 (leaf 3) part4_2224)) (ask 51 (ask 15 (leaf 3) part4_2225) (leaf 2))))

def part4_2227 : Tree :=
  (ask 51 (ask 81 (ask 1 (leaf 5) (ask 9 (leaf 3) (leaf 2))) (leaf 2)) (leaf 2))

def part4_2228 : Tree :=
  (ask 1 (leaf 5) (ask 11 (leaf 5) (ask 21 (leaf 5) (leaf 2))))

def part4_2229 : Tree :=
  (ask 101 (ask 1 (leaf 5) (ask 61 (leaf 5) (ask 5 (leaf 3) (leaf 2)))) (ask 52 (leaf 2) (ask 129 (ask 4 (leaf 5) (leaf 3)) (ask 206 part4_559 (leaf 7)))))

def part4_2230 : Tree :=
  (ask 9 (leaf 3) (ask 15 (leaf 3) (ask 21 (leaf 3) (leaf 2))))

def part4_2231 : Tree :=
  (ask 108 (leaf 3) (ask 17 (ask 22 (leaf 5) (leaf 3)) (ask 129 (ask 4 (leaf 5) (leaf 3)) (ask 31 (leaf 5) (leaf 7)))))

def part4_2232 : Tree :=
  (ask 17 (leaf 3) (leaf 2))

def part4_2233 : Tree :=
  (ask 38 (ask 11 (ask 5 (leaf 3) (ask 1 (leaf 5) part4_2232)) (ask 29 (ask 19 (leaf 5) part4_784) (leaf 2))) (ask 199 (leaf 5) (ask 206 (ask 1 (leaf 5) part4_784) (ask 129 part4_360 (leaf 7)))))

def part4_2234 : Tree :=
  (ask 129 (leaf 3) (leaf 7))

def part4_2235 : Tree :=
  (ask 101 (leaf 5) (leaf 7))

def part4_2236 : Tree :=
  (ask 59 (ask 129 (leaf 5) (leaf 7)) (leaf 7))

def part4_2237 : Tree :=
  (ask 206 (ask 31 (leaf 5) (ask 101 (ask 1 (leaf 5) (leaf 3)) (ask 108 part4_791 (leaf 7)))) (ask 150 (ask 108 (leaf 3) (ask 129 (leaf 3) (leaf 7))) (ask 108 (ask 73 (leaf 5) part4_2234) (ask 31 part4_2235 part4_2236))))

def part4_2238 : Tree :=
  (ask 9 (leaf 5) (leaf 7))

def part4_2239 : Tree :=
  (ask 17 (ask 4 (ask 19 (leaf 5) (leaf 3)) (leaf 3)) (ask 164 (ask 4 (leaf 5) (ask 19 (leaf 5) (leaf 3))) (ask 87 (leaf 3) (ask 2 (leaf 7) part4_2238))))

def part4_2240 : Tree :=
  (ask 17 (leaf 3) (ask 122 (leaf 3) (ask 164 (ask 4 (leaf 5) (leaf 3)) (leaf 7))))

def part4_2241 : Tree :=
  (ask 37 (leaf 5) (ask 5 (leaf 3) (leaf 2)))

def part4_2242 : Tree :=
  (ask 164 (ask 9 (leaf 5) (leaf 7)) (leaf 7))

def part4_2243 : Tree :=
  (ask 2 (ask 101 (ask 16 (ask 37 (leaf 7) (leaf 3)) (leaf 3)) (ask 205 (leaf 7) (ask 122 part4_2241 part4_2167))) (ask 199 (ask 164 (leaf 5) (ask 9 (leaf 5) (leaf 7))) (ask 23 (ask 38 part4_59 (leaf 7)) (ask 31 part4_2235 part4_2242))))

def part4_2244 : Tree :=
  (ask 52 (leaf 2) (leaf 7))

def part4_2245 : Tree :=
  (ask 38 (ask 17 (ask 5 (leaf 3) (ask 37 (leaf 5) part4_411)) (ask 23 (ask 37 (leaf 7) part4_784) (leaf 2))) (ask 157 (ask 23 (ask 30 (leaf 7) (leaf 5)) (leaf 5)) (ask 163 (leaf 7) (ask 17 part4_1443 part4_2244))))

def part4_2246 : Tree :=
  (ask 129 (ask 164 (leaf 5) (leaf 7)) (leaf 7))

def part4_2247 : Tree :=
  (ask 205 (leaf 7) (ask 38 (ask 143 (ask 13 (leaf 5) (leaf 3)) (ask 52 (leaf 2) (leaf 7))) (ask 87 (ask 192 part4_1443 (leaf 7)) (ask 31 part4_2235 part4_2246))))

def part4_2248 : Tree :=
  (ask 108 (leaf 3) (leaf 7))

def part4_2249 : Tree :=
  (ask 199 (leaf 5) (leaf 7))

def part4_2250 : Tree :=
  (ask 129 (ask 199 (ask 4 (leaf 5) (ask 19 (leaf 5) (leaf 3))) (ask 87 (leaf 3) (ask 164 (leaf 5) part4_2248))) (ask 108 (ask 178 (ask 13 (leaf 5) (leaf 2)) (ask 87 (leaf 3) (leaf 7))) (ask 31 (ask 101 (leaf 5) (leaf 7)) (ask 164 part4_2249 (leaf 7)))))

def part4_2251 : Tree :=
  (ask 108 (leaf 5) (leaf 7))

def part4_2252 : Tree :=
  (ask 136 (leaf 5) (leaf 7))

def part4_2253 : Tree :=
  (ask 156 (ask 1 (leaf 5) (leaf 3)) (leaf 7))

def part4_2254 : Tree :=
  (ask 73 (ask 108 (leaf 5) (leaf 7)) (leaf 7))

def part4_2255 : Tree :=
  (ask 5 (ask 80 (ask 150 (leaf 5) (leaf 7)) (leaf 7)) (ask 19 (ask 129 (ask 164 (leaf 5) (leaf 7)) (leaf 7)) (ask 31 (ask 101 part4_2252 (leaf 7)) (ask 38 part4_2254 (leaf 7)))))

def part4_2256 : Tree :=
  (ask 23 (ask 73 (ask 38 (leaf 5) (ask 108 (leaf 5) (leaf 7))) (ask 86 (ask 101 part4_472 (leaf 7)) (ask 38 part4_2251 (leaf 7)))) (ask 171 (ask 31 (ask 101 (leaf 5) part4_2252) (ask 51 part4_2253 (leaf 7))) (ask 17 (ask 52 part4_1388 (leaf 7)) (ask 12 (leaf 7) part4_2255))))

def part4_2257 : Tree :=
  (ask 66 (ask 136 (ask 150 (ask 21 part4_2226 part4_2227) (ask 31 part4_2228 part4_2229)) (ask 87 (ask 150 part4_2230 part4_2231) (ask 164 part4_2233 part4_2237))) (ask 59 (ask 129 (ask 199 part4_2191 part4_2239) (ask 185 part4_2240 part4_2243)) (ask 2 (ask 122 part4_2245 part4_2247) (ask 114 part4_2250 part4_2256))))

def part4_2258 : Tree :=
  (ask 91 (leaf 5) (ask 5 (leaf 3) (ask 11 (leaf 5) (leaf 2))))

def part4_2259 : Tree :=
  (ask 16 (leaf 5) (ask 46 (leaf 5) (ask 61 (leaf 5) (leaf 3))))

def part4_2260 : Tree :=
  (ask 16 (ask 46 (leaf 5) (ask 61 (leaf 5) (leaf 3))) (ask 46 (ask 61 (leaf 5) (leaf 3)) (leaf 3)))

def part4_2261 : Tree :=
  (ask 16 (ask 58 (leaf 7) (ask 1 (leaf 5) (leaf 3))) (leaf 3))

def part4_2262 : Tree :=
  (ask 16 (leaf 5) (ask 206 (ask 1 (leaf 5) (leaf 3)) (leaf 7)))

def part4_2263 : Tree :=
  (ask 35 (leaf 3) (ask 1 (leaf 5) (ask 11 (leaf 3) (leaf 2))))

def part4_2264 : Tree :=
  (ask 21 (ask 1 (leaf 5) (ask 61 (leaf 5) (ask 5 (leaf 3) (leaf 2)))) (ask 11 (ask 1 (leaf 5) (ask 5 (leaf 3) (leaf 2))) (leaf 2)))

def part4_2265 : Tree :=
  (ask 59 (leaf 3) (ask 108 (ask 13 (leaf 5) (ask 9 (leaf 3) (leaf 2))) (ask 206 (ask 1 (leaf 5) (leaf 3)) (leaf 7))))

def part4_2266 : Tree :=
  (ask 1 (leaf 5) (ask 16 (leaf 5) (ask 46 (leaf 5) (leaf 3))))

def part4_2267 : Tree :=
  (ask 206 (ask 1 (leaf 5) (ask 61 (leaf 5) (ask 5 (leaf 3) (leaf 2)))) (ask 8 (leaf 7) (ask 1 (leaf 5) (leaf 7))))

def part4_2268 : Tree :=
  (ask 45 (ask 1 (ask 16 (leaf 5) (leaf 3)) (leaf 3)) (ask 206 (ask 1 (leaf 5) (ask 16 (leaf 5) (leaf 3))) (ask 108 (leaf 3) (ask 8 (leaf 7) part4_1586))))

def part4_2269 : Tree :=
  (ask 25 (leaf 5) (leaf 3))

def part4_2270 : Tree :=
  (ask 206 (ask 8 (leaf 7) (ask 1 (leaf 5) (leaf 7))) (leaf 7))

def part4_2271 : Tree :=
  (ask 143 (ask 17 (leaf 3) (ask 59 (leaf 3) (leaf 7))) (ask 17 (ask 122 (ask 22 (leaf 5) (leaf 3)) (leaf 7)) (ask 45 (ask 150 part4_2269 (leaf 7)) (ask 59 part4_2157 part4_2270))))

def part4_2272 : Tree :=
  (ask 31 (ask 136 (ask 1 (leaf 5) (ask 61 (leaf 5) part4_2258)) (ask 171 (ask 1 part4_2259 part4_2260) (ask 2 part4_2261 part4_2262))) (ask 38 (ask 17 (ask 5 (leaf 3) part4_2263) (ask 136 part4_2264 part4_2265)) (ask 136 (ask 171 part4_2266 part4_2267) (ask 171 part4_2268 part4_2271))))

def part4_2273 : Tree :=
  (ask 80 (leaf 3) (ask 122 (ask 22 (leaf 5) (leaf 3)) (ask 31 (leaf 5) (ask 73 (leaf 5) (leaf 7)))))

def part4_2274 : Tree :=
  (ask 164 (leaf 3) (ask 122 (ask 22 (leaf 5) (leaf 3)) (ask 31 (ask 6 (leaf 5) (leaf 2)) (leaf 7))))

def part4_2275 : Tree :=
  (ask 52 (ask 12 (leaf 5) (ask 27 (leaf 5) (leaf 3))) (ask 59 (leaf 3) (ask 206 (ask 1 (leaf 5) (leaf 3)) (ask 87 (leaf 5) (leaf 7)))))

def part4_2276 : Tree :=
  (ask 136 (ask 171 (leaf 5) (leaf 7)) (leaf 7))

def part4_2277 : Tree :=
  (ask 31 (ask 136 (leaf 5) (ask 171 (leaf 5) (leaf 7))) (ask 59 (ask 164 (ask 4 (leaf 5) (leaf 3)) (leaf 7)) (ask 45 (ask 80 (leaf 5) (leaf 7)) (ask 52 part4_1388 part4_2276))))

def part4_2278 : Tree :=
  (ask 136 (leaf 5) (ask 2 (ask 9 (leaf 7) (leaf 5)) (leaf 5)))

def part4_2279 : Tree :=
  (ask 136 (ask 2 (ask 9 (leaf 7) (leaf 5)) (leaf 5)) (ask 206 (ask 72 (leaf 7) (ask 6 (leaf 5) (leaf 3))) (leaf 7)))

def part4_2280 : Tree :=
  (ask 206 (ask 9 (leaf 7) (ask 114 (leaf 7) (ask 6 (leaf 5) (leaf 3)))) (leaf 7))

def part4_2281 : Tree :=
  (ask 13 (leaf 5) (ask 5 (leaf 3) (leaf 2)))

def part4_2282 : Tree :=
  (ask 80 (leaf 5) (leaf 7))

def part4_2283 : Tree :=
  (ask 171 (ask 206 (leaf 5) (leaf 7)) (leaf 7))

def part4_2284 : Tree :=
  (ask 8 (ask 59 (ask 1 (ask 22 (leaf 7) (leaf 3)) (leaf 3)) (ask 127 (leaf 7) (ask 38 part4_2281 part4_2252))) (ask 136 (ask 171 (leaf 5) (ask 206 (leaf 5) (leaf 7))) (ask 29 (ask 59 part4_360 (leaf 7)) (ask 45 part4_2282 part4_2283))))

def part4_2285 : Tree :=
  (ask 59 (leaf 3) (ask 164 (leaf 3) (ask 143 (ask 13 (leaf 5) (leaf 3)) (leaf 7))))

def part4_2286 : Tree :=
  (ask 52 (ask 87 (leaf 5) (leaf 7)) (leaf 7))

def part4_2287 : Tree :=
  (ask 143 (ask 59 (leaf 3) (ask 80 (leaf 3) (leaf 7))) (ask 59 (ask 164 (ask 4 (leaf 5) (leaf 3)) (leaf 7)) (ask 31 (ask 136 (leaf 5) (leaf 7)) (ask 45 part4_2282 part4_2286))))

def part4_2288 : Tree :=
  (ask 67 (leaf 7) (ask 40 (leaf 5) (leaf 3)))

def part4_2289 : Tree :=
  (ask 59 (leaf 3) (leaf 7))

def part4_2290 : Tree :=
  (ask 206 (ask 1 (leaf 5) (leaf 3)) (leaf 7))

def part4_2291 : Tree :=
  (ask 38 (ask 73 (leaf 5) (leaf 7)) (ask 45 (ask 80 (leaf 5) (leaf 7)) (ask 59 (ask 94 (leaf 5) (leaf 7)) (leaf 7))))

def part4_2292 : Tree :=
  (ask 82 (ask 80 (ask 187 (leaf 7) (ask 19 (leaf 7) part4_2269)) (leaf 7)) (ask 25 (ask 100 (ask 32 part4_659 (leaf 5)) (ask 80 part4_2288 (leaf 7))) (ask 122 (ask 38 (leaf 3) part4_2289) (ask 11 part4_2290 part4_2291))))

def part4_2293 : Tree :=
  (ask 108 (ask 13 (leaf 5) (leaf 3)) (leaf 7))

def part4_2294 : Tree :=
  (ask 73 (leaf 5) (ask 108 (leaf 5) (leaf 7)))

def part4_2295 : Tree :=
  (ask 27 (leaf 7) (ask 32 (leaf 7) (ask 42 (leaf 7) (ask 31 part4_2252 part4_2291))))

def part4_2296 : Tree :=
  (ask 26 (ask 31 (ask 136 (leaf 5) (ask 171 (leaf 5) (leaf 7))) (ask 38 (ask 143 part4_59 (leaf 7)) (ask 59 part4_2157 part4_2276))) (ask 9 (ask 94 (ask 59 (leaf 5) part4_2179) (ask 93 part4_2293 part4_2236)) (ask 33 (ask 38 part4_2294 part4_2254) (ask 22 (leaf 7) part4_2295))))

def part4_2297 : Tree :=
  (ask 17 (ask 38 (ask 59 (leaf 3) (ask 164 (leaf 3) part4_2273)) (ask 143 (ask 80 (leaf 3) part4_2274) (ask 122 part4_2275 part4_2277))) (ask 16 (ask 31 (ask 171 part4_2278 part4_2279) (ask 37 part4_2280 part4_2284)) (ask 2 (ask 38 part4_2285 part4_2287) (ask 5 part4_2292 part4_2296))))

def part4_2298 : Tree :=
  (ask 52 (ask 47 (ask 27 (leaf 5) (ask 57 (leaf 5) part4_784)) (ask 27 (ask 37 (leaf 5) (leaf 2)) (leaf 2))) (ask 59 (leaf 3) (ask 149 (ask 16 (leaf 7) (leaf 3)) (ask 27 (leaf 5) (leaf 2)))))

def part4_2299 : Tree :=
  (ask 5 (leaf 3) (ask 35 (leaf 3) (ask 37 (leaf 5) (ask 11 (leaf 3) (leaf 2)))))

def part4_2300 : Tree :=
  (ask 23 (ask 65 (ask 37 (leaf 7) (ask 5 (leaf 3) (leaf 2))) (leaf 2)) (leaf 2))

def part4_2301 : Tree :=
  (ask 27 (leaf 5) (leaf 2))

def part4_2302 : Tree :=
  (ask 184 (ask 23 (ask 37 (leaf 7) (ask 79 (leaf 7) part4_784)) (ask 9 (ask 37 (leaf 7) (leaf 2)) (leaf 2))) (ask 59 (leaf 3) (ask 143 (ask 13 (leaf 5) (leaf 3)) (ask 52 part4_2301 (leaf 7)))))

def part4_2303 : Tree :=
  (ask 17 (leaf 5) (ask 23 (ask 9 (leaf 7) (leaf 5)) (leaf 5)))

def part4_2304 : Tree :=
  (ask 44 (ask 93 (leaf 7) (ask 23 (ask 9 (leaf 7) (leaf 3)) (ask 17 (leaf 5) (leaf 2)))) (ask 17 (leaf 5) (ask 52 (leaf 5) (leaf 7))))

def part4_2305 : Tree :=
  (ask 163 (leaf 7) (ask 121 (leaf 7) (ask 164 (ask 19 (leaf 5) part4_784) (ask 87 part4_1443 (leaf 7)))))

def part4_2306 : Tree :=
  (ask 80 (leaf 3) (leaf 7))

def part4_2307 : Tree :=
  (ask 66 (leaf 5) (leaf 7))

def part4_2308 : Tree :=
  (ask 17 (ask 52 (ask 37 (leaf 5) (ask 67 (leaf 5) part4_784)) (ask 59 (leaf 3) (ask 87 (leaf 5) part4_2306))) (ask 94 (ask 52 (leaf 2) (ask 66 (leaf 2) (leaf 7))) (ask 80 (ask 185 part4_2269 part4_2244) (ask 31 part4_2307 part4_2286))))

def part4_2309 : Tree :=
  (ask 51 (leaf 7) (ask 86 (leaf 7) (ask 17 (leaf 5) (ask 59 (leaf 5) (leaf 7)))))

def part4_2310 : Tree :=
  (ask 52 (ask 9 (leaf 7) (ask 149 (leaf 7) (ask 17 (leaf 5) (leaf 2)))) (leaf 7))

def part4_2311 : Tree :=
  (ask 38 (ask 73 (leaf 5) (leaf 7)) (leaf 7))

def part4_2312 : Tree :=
  (ask 52 (ask 17 (leaf 5) (ask 87 (leaf 5) (leaf 7))) (ask 17 (ask 157 (leaf 5) (ask 38 (leaf 3) (leaf 7))) (ask 45 (ask 150 part4_2269 (leaf 7)) (ask 31 part4_2307 part4_2311))))

def part4_2313 : Tree :=
  (ask 38 (leaf 2) (leaf 7))

def part4_2314 : Tree :=
  (ask 108 (ask 171 (ask 27 (leaf 3) (ask 1 (leaf 5) part4_791)) (ask 27 (ask 13 (leaf 7) part4_791) (leaf 2))) (ask 31 (ask 13 (ask 27 (leaf 7) (leaf 5)) (leaf 5)) (ask 13 (leaf 7) (ask 171 part4_472 part4_2313))))

def part4_2315 : Tree :=
  (ask 59 (ask 94 (leaf 5) (leaf 7)) (leaf 7))

def part4_2316 : Tree :=
  (ask 97 (leaf 7) (ask 38 (ask 143 (ask 13 (leaf 5) (leaf 3)) (ask 52 (leaf 2) (leaf 7))) (ask 45 (ask 150 part4_2269 (leaf 7)) (ask 31 part4_2252 part4_2315))))

def part4_2317 : Tree :=
  (ask 185 (ask 45 (ask 25 (leaf 5) (ask 40 (leaf 5) (leaf 3))) (ask 17 (leaf 3) (ask 80 part4_2269 (leaf 7)))) (ask 38 (ask 143 (ask 13 (leaf 5) (leaf 3)) (ask 52 (leaf 2) (leaf 7))) (ask 45 (ask 80 (leaf 5) (leaf 7)) (ask 59 part4_2157 (leaf 7)))))

def part4_2318 : Tree :=
  (ask 104 (ask 4 (leaf 5) (leaf 3)) (leaf 7))

def part4_2319 : Tree :=
  (ask 5 (ask 45 (ask 80 (leaf 5) (leaf 7)) (leaf 7)) (ask 19 (ask 94 (ask 129 (leaf 5) (leaf 7)) (leaf 7)) (ask 31 (ask 66 part4_2252 (leaf 7)) (ask 38 part4_2254 (leaf 7)))))

def part4_2320 : Tree :=
  (ask 48 (ask 73 (ask 38 (leaf 5) (ask 108 (leaf 5) (leaf 7))) (ask 69 (ask 129 part4_360 (leaf 7)) (ask 38 part4_2251 (leaf 7)))) (ask 59 (ask 94 (ask 129 (leaf 5) part4_2167) (ask 164 part4_2318 (leaf 7))) (ask 17 (ask 52 part4_1388 (leaf 7)) (ask 12 (leaf 7) part4_2319))))

def part4_2321 : Tree :=
  (ask 122 (ask 38 (ask 17 (ask 142 part4_2298 part4_2299) (ask 94 part4_2300 part4_2302)) (ask 157 (ask 87 part4_2303 part4_2304) (ask 9 part4_2305 part4_2308))) (ask 37 (ask 79 (ask 16 (leaf 7) part4_2309) (ask 184 part4_2310 part4_2312)) (ask 6 (ask 66 part4_2314 part4_2316) (ask 20 part4_2317 part4_2320))))

def part4_2322 : Tree :=
  (ask 118 (leaf 7) (ask 1 (leaf 5) (leaf 3)))

def part4_2323 : Tree :=
  (ask 34 (leaf 7) (leaf 3))

def part4_2324 : Tree :=
  (ask 156 (ask 206 (ask 31 (leaf 5) (ask 181 part4_684 part4_791)) (ask 76 (ask 13 (leaf 7) part4_2322) (ask 13 part4_2323 (leaf 3)))) (ask 13 (leaf 7) (ask 118 (leaf 7) (ask 34 (leaf 7) part4_472))))

def part4_2325 : Tree :=
  (ask 45 (ask 13 (ask 20 (ask 34 (leaf 7) (leaf 3)) (leaf 3)) (leaf 3)) (ask 150 (ask 13 (ask 20 (leaf 7) (leaf 3)) (leaf 3)) (ask 171 (ask 20 (leaf 7) part4_314) (leaf 7))))

def part4_2326 : Tree :=
  (ask 121 (leaf 5) (ask 191 (leaf 5) (ask 51 (ask 1 (leaf 5) (leaf 3)) (ask 16 (leaf 2) (leaf 7)))))

def part4_2327 : Tree :=
  (ask 73 (leaf 5) (leaf 7))

def part4_2328 : Tree :=
  (ask 59 (ask 94 (leaf 5) (leaf 7)) (ask 136 (ask 206 (leaf 5) (leaf 7)) (leaf 7)))

def part4_2329 : Tree :=
  (ask 171 (ask 136 (ask 1 (leaf 5) (ask 61 (leaf 5) part4_791)) (ask 87 (leaf 3) (ask 51 part4_472 (leaf 7)))) (ask 52 (ask 38 (leaf 2) (ask 80 (leaf 2) (leaf 7))) (ask 30 (ask 45 part4_2269 part4_2313) (ask 38 part4_2327 part4_2328))))

def part4_2330 : Tree :=
  (ask 38 (ask 20 (leaf 7) (ask 55 (leaf 7) (ask 90 (leaf 7) (leaf 5)))) (leaf 7))

def part4_2331 : Tree :=
  (ask 45 (ask 80 (leaf 5) (leaf 7)) (leaf 7))

def part4_2332 : Tree :=
  (ask 118 (leaf 7) (ask 9 (ask 129 (ask 4 (leaf 5) (leaf 3)) (leaf 7)) (ask 17 (ask 52 (leaf 5) (leaf 7)) (ask 31 part4_2252 part4_2331))))

def part4_2333 : Tree :=
  (ask 80 (ask 150 (leaf 5) (leaf 7)) (leaf 7))

def part4_2334 : Tree :=
  (ask 45 (ask 80 (ask 25 (leaf 5) (ask 40 (leaf 5) (leaf 3))) (ask 87 (leaf 3) (ask 150 part4_2269 (leaf 7)))) (ask 108 (ask 178 (ask 13 (leaf 5) (leaf 2)) (ask 87 (leaf 3) (leaf 7))) (ask 31 (ask 136 (leaf 5) (leaf 7)) (ask 59 part4_2157 part4_2333))))

def part4_2335 : Tree :=
  (ask 23 (ask 13 (leaf 5) (leaf 3)) (leaf 7))

def part4_2336 : Tree :=
  (ask 31 (ask 136 (leaf 5) (leaf 7)) (leaf 7))

def part4_2337 : Tree :=
  (ask 171 (leaf 5) (ask 206 (leaf 5) (leaf 7)))

def part4_2338 : Tree :=
  (ask 5 (ask 45 (ask 80 (leaf 5) (leaf 7)) (leaf 7)) (ask 19 (ask 59 (ask 94 (leaf 5) (leaf 7)) (leaf 7)) (ask 73 (ask 108 part4_2181 (leaf 7)) (ask 136 part4_2283 (leaf 7)))))

def part4_2339 : Tree :=
  (ask 9 (ask 94 (ask 59 (leaf 5) (ask 129 (leaf 5) (leaf 7))) (ask 51 (ask 171 part4_472 (leaf 7)) (ask 38 part4_2327 part4_2236))) (ask 38 (ask 73 (ask 108 (leaf 5) part4_2181) (ask 143 part4_2335 part4_2336)) (ask 31 (ask 136 part4_2337 part4_2283) (ask 12 (leaf 7) part4_2338))))

def part4_2340 : Tree :=
  (ask 100 (leaf 5) (ask 205 (leaf 5) (ask 65 (ask 25 (leaf 5) (leaf 3)) (leaf 7))))

def part4_2341 : Tree :=
  (ask 185 (ask 150 (leaf 5) (ask 30 (leaf 5) (leaf 7))) (ask 9 (ask 129 (ask 4 (leaf 5) (leaf 3)) (leaf 7)) (ask 38 (ask 73 (leaf 5) (leaf 7)) (ask 150 part4_1165 (leaf 7)))))

def part4_2342 : Tree :=
  (ask 59 (ask 94 (ask 9 (leaf 5) (ask 39 (leaf 5) (leaf 3))) (ask 17 (leaf 3) (ask 164 part4_360 (leaf 7)))) (ask 38 (ask 143 (ask 13 (leaf 5) (leaf 3)) (ask 52 (leaf 2) (leaf 7))) (ask 80 (ask 150 (leaf 5) (leaf 7)) (ask 94 part4_2179 (leaf 7)))))

def part4_2343 : Tree :=
  (ask 5 (ask 150 (ask 185 (leaf 5) (leaf 7)) (leaf 7)) (ask 19 (ask 59 (ask 94 (leaf 5) (leaf 7)) (leaf 7)) (ask 31 (ask 66 part4_2252 (leaf 7)) (ask 38 part4_2254 (leaf 7)))))

def part4_2344 : Tree :=
  (ask 23 (ask 73 (ask 38 (leaf 5) (ask 108 (leaf 5) (leaf 7))) (ask 65 (ask 80 part4_2269 (leaf 7)) (ask 38 part4_2251 (leaf 7)))) (ask 80 (ask 150 (ask 185 (leaf 5) part4_1165) (ask 185 part4_1165 (leaf 7))) (ask 17 (ask 52 part4_1388 (leaf 7)) (ask 12 (leaf 7) part4_2343))))

def part4_2345 : Tree :=
  (ask 94 (ask 129 (leaf 5) (ask 164 (leaf 5) (ask 199 (leaf 5) (leaf 7)))) (ask 199 (ask 129 (leaf 5) (ask 164 (leaf 5) (leaf 7))) (ask 108 (ask 48 part4_59 (leaf 7)) (ask 129 part4_2167 (leaf 7)))))

def part4_2346 : Tree :=
  (ask 153 (ask 8 (leaf 5) (leaf 3)) (leaf 7))

def part4_2347 : Tree :=
  (ask 174 (ask 14 (leaf 5) (leaf 3)) (leaf 7))

def part4_2348 : Tree :=
  (ask 5 (ask 45 (ask 80 (leaf 5) (leaf 7)) (leaf 7)) (ask 19 (ask 94 (ask 164 (leaf 5) (leaf 7)) (leaf 7)) (ask 31 (ask 66 part4_2252 (leaf 7)) (ask 38 part4_2254 (leaf 7)))))

def part4_2349 : Tree :=
  (ask 48 (ask 69 (ask 45 (leaf 3) (ask 108 part4_286 part4_2157)) (ask 38 (ask 73 (leaf 5) part4_2251) (ask 108 part4_2346 (leaf 7)))) (ask 129 (ask 164 (ask 94 (leaf 5) part4_2249) (ask 69 part4_2347 (leaf 7))) (ask 17 (ask 52 part4_1388 (leaf 7)) (ask 12 (leaf 7) part4_2348))))

def part4_2350 : Tree :=
  (ask 178 (leaf 5) (leaf 7))

def part4_2351 : Tree :=
  (ask 178 (ask 8 (leaf 5) (leaf 3)) (leaf 7))

def part4_2352 : Tree :=
  (ask 17 (leaf 5) (leaf 7))

def part4_2353 : Tree :=
  (ask 45 (ask 80 (leaf 5) (leaf 7)) (ask 59 (ask 94 (leaf 5) (leaf 7)) (ask 73 (ask 108 (leaf 5) (leaf 7)) (leaf 7))))

def part4_2354 : Tree :=
  (ask 11 (leaf 7) (ask 21 (leaf 7) (ask 26 (leaf 7) (ask 27 part4_2352 part4_2353))))

def part4_2355 : Tree :=
  (ask 38 (ask 73 (ask 108 (leaf 5) (ask 143 (leaf 5) part4_2350)) (ask 108 (ask 143 (leaf 5) part4_2350) (ask 143 part4_2350 (leaf 7)))) (ask 118 (ask 143 (ask 73 (leaf 5) part4_2251) (ask 73 part4_2351 (leaf 7))) (ask 16 (ask 31 part4_2307 (leaf 7)) (ask 1 (leaf 7) part4_2354))))

def part4_2356 : Tree :=
  (ask 143 (ask 28 (leaf 5) (leaf 3)) (leaf 7))

def part4_2357 : Tree :=
  (ask 52 (leaf 5) (leaf 7))

def part4_2358 : Tree :=
  (ask 11 (leaf 7) (ask 21 (leaf 7) (ask 26 (leaf 7) (ask 17 part4_2357 part4_2291))))

def part4_2359 : Tree :=
  (ask 52 (leaf 5) (ask 87 (leaf 5) (leaf 7)))

def part4_2360 : Tree :=
  (ask 87 (ask 192 (ask 32 (leaf 5) (leaf 3)) (leaf 7)) (leaf 7))

def part4_2361 : Tree :=
  (ask 31 (ask 66 (leaf 5) (leaf 7)) (ask 45 (ask 80 (leaf 5) (leaf 7)) (ask 59 (ask 94 (leaf 5) (leaf 7)) (leaf 7))))

def part4_2362 : Tree :=
  (ask 18 (leaf 7) (ask 28 (leaf 7) (ask 33 (leaf 7) (ask 17 part4_2357 part4_2361))))

def part4_2363 : Tree :=
  (ask 31 (ask 41 (leaf 5) (ask 76 (leaf 5) (leaf 7))) (ask 66 (ask 136 (leaf 5) (leaf 7)) (leaf 7)))

def part4_2364 : Tree :=
  (ask 31 (ask 41 (ask 66 (leaf 5) (leaf 7)) (leaf 7)) (ask 45 (ask 80 (ask 55 (leaf 5) (leaf 7)) (leaf 7)) (ask 59 (ask 94 part4_2179 (leaf 7)) (leaf 7))))

def part4_2365 : Tree :=
  (ask 55 (leaf 5) (leaf 7))

def part4_2366 : Tree :=
  (ask 30 (ask 55 (ask 80 (leaf 5) (ask 150 (leaf 5) (leaf 7))) (ask 90 (ask 80 (leaf 5) (leaf 7)) (leaf 7))) (ask 44 (ask 34 (ask 59 (leaf 5) (leaf 7)) (leaf 7)) (ask 65 (ask 100 part4_2365 (leaf 7)) (leaf 7))))

def part4_2367 : Tree :=
  (ask 79 (leaf 5) (leaf 7))

def part4_2368 : Tree :=
  (ask 44 (leaf 5) (leaf 7))

def part4_2369 : Tree :=
  (ask 34 (leaf 5) (leaf 7))

def part4_2370 : Tree :=
  (ask 37 (leaf 5) (leaf 7))

def part4_2371 : Tree :=
  (ask 32 (leaf 7) (leaf 5))

def part4_2372 : Tree :=
  (ask 4 (ask 94 (ask 129 (ask 164 part4_2371 (leaf 7)) (leaf 7)) (leaf 7)) (ask 21 (ask 31 (ask 66 part4_255 (leaf 7)) (leaf 7)) (ask 38 (ask 73 part4_2251 (leaf 7)) (ask 80 part4_2158 (leaf 7)))))

def part4_2373 : Tree :=
  (ask 59 (ask 94 (ask 34 (ask 44 (leaf 5) part4_2367) (ask 69 part4_2368 (leaf 7))) (ask 129 (ask 164 part4_2369 (leaf 7)) (leaf 7))) (ask 17 (ask 52 (ask 87 part4_2370 (leaf 7)) (leaf 7)) (ask 12 (leaf 7) (ask 22 (leaf 7) part4_2372))))

def part4_2374 : Tree :=
  (ask 23 (ask 128 (ask 73 (ask 38 (leaf 5) part4_2251) (ask 38 part4_2356 (leaf 7))) (ask 16 (ask 31 part4_2307 (leaf 7)) (ask 1 (leaf 7) part4_2358))) (ask 27 (ask 132 (ask 17 part4_2359 part4_2360) (ask 8 (leaf 7) part4_2362)) (ask 16 (ask 51 part4_2363 part4_2364) (ask 45 part4_2366 part4_2373))))

def part4_2375 : Tree :=
  (ask 6 (ask 66 (ask 27 (ask 146 part4_2324 part4_2325) (ask 31 part4_2326 part4_2329)) (ask 97 (ask 13 part4_2330 part4_2332) (ask 30 part4_2334 part4_2339))) (ask 20 (ask 45 (ask 80 part4_2340 part4_2341) (ask 44 part4_2342 part4_2344)) (ask 9 (ask 59 part4_2345 part4_2349) (ask 13 part4_2355 part4_2374))))

def part4_2376 : Tree :=
  (ask 10 (ask 38 (ask 5 (ask 145 part4_2102 part4_2113) (ask 82 part4_2121 part4_2133)) (ask 45 (ask 80 part4_2138 part4_2149) (ask 52 part4_2160 part4_2185))) (ask 24 (ask 94 (ask 29 part4_2197 part4_2214) (ask 45 part4_2223 part4_2257)) (ask 101 (ask 66 part4_2272 part4_2297) (ask 2 part4_2321 part4_2375))))

def part4_2377 : Tree :=
  (ask 19 (ask 26 (ask 33 (leaf 7) (ask 68 (leaf 7) part4_226)) (ask 46 (leaf 7) (ask 61 (leaf 7) part4_10))) (ask 44 (leaf 7) (ask 79 (leaf 7) (ask 54 (leaf 7) (leaf 5)))))

def part4_2378 : Tree :=
  (ask 60 (leaf 7) (ask 95 (leaf 7) (ask 165 (leaf 7) (leaf 5))))

def part4_2379 : Tree :=
  (ask 142 (leaf 7) (leaf 5))

def part4_2380 : Tree :=
  (ask 53 (ask 37 (ask 12 (ask 5 part4_2377 part4_2378) (leaf 7)) (ask 72 (leaf 7) (ask 107 (leaf 7) part4_2379))) (ask 88 (ask 58 (leaf 7) (ask 93 (leaf 7) part4_137)) (ask 123 (ask 158 (leaf 7) part4_441) (ask 158 part4_441 (leaf 5)))))

def part4_2381 : Tree :=
  (ask 67 (ask 53 (ask 37 (leaf 7) (ask 72 (leaf 7) part4_30)) (ask 88 (leaf 7) (ask 123 (leaf 7) (leaf 5)))) (ask 102 (ask 137 (leaf 7) (ask 172 (leaf 7) (leaf 5))) (ask 137 (ask 172 (leaf 7) (leaf 5)) (leaf 5))))

def part4_2382 : Tree :=
  (ask 32 (ask 58 (ask 46 (leaf 7) (ask 81 (leaf 7) part4_430)) (ask 93 (leaf 7) (ask 128 (leaf 7) (leaf 5)))) (ask 67 (leaf 7) (ask 102 (leaf 7) (leaf 5))))

def part4_2383 : Tree :=
  (ask 121 (ask 156 (leaf 7) (ask 191 (leaf 7) (leaf 5))) (ask 156 (ask 191 (leaf 7) (leaf 5)) (leaf 5)))

def part4_2384 : Tree :=
  (ask 21 (ask 28 (ask 35 (ask 42 (leaf 7) part4_100) (ask 70 (leaf 7) part4_471)) (ask 58 (leaf 7) (ask 63 (leaf 7) (leaf 5)))) (ask 16 (leaf 7) (ask 86 (leaf 7) (leaf 5))))

def part4_2385 : Tree :=
  (ask 95 (leaf 7) (ask 200 (leaf 7) (ask 8 (leaf 5) (leaf 3))))

def part4_2386 : Tree :=
  (ask 135 (ask 205 (leaf 7) (leaf 5)) (leaf 5))

def part4_2387 : Tree :=
  (ask 8 (ask 15 (ask 22 (ask 29 (leaf 7) part4_26) (ask 57 (leaf 7) part4_29)) (ask 65 (leaf 7) (ask 50 (leaf 7) (leaf 5)))) (ask 58 (leaf 7) (ask 93 (leaf 7) (leaf 5))))

def part4_2388 : Tree :=
  (ask 72 (ask 79 (leaf 7) (leaf 5)) (leaf 3))

def part4_2389 : Tree :=
  (ask 9 (ask 65 (ask 16 (ask 32 part4_2380 part4_2381) (ask 86 part4_2382 part4_2383)) (ask 170 (ask 14 part4_2384 (leaf 7)) (ask 100 part4_2385 part4_2386))) (ask 114 (ask 16 (ask 1 part4_2387 (leaf 7)) (ask 86 (leaf 7) part4_920)) (ask 44 (ask 144 (leaf 7) part4_2388) (ask 79 part4_1030 (leaf 5)))))

def part4_2390 : Tree :=
  (ask 72 (leaf 7) (ask 107 (leaf 7) (leaf 5)))

def part4_2391 : Tree :=
  (ask 21 (ask 28 (ask 35 (ask 37 (leaf 7) part4_2390) (ask 70 (leaf 7) part4_471)) (ask 58 (leaf 7) (ask 63 (leaf 7) (leaf 5)))) (ask 16 (leaf 7) (ask 86 (leaf 7) (leaf 5))))

def part4_2392 : Tree :=
  (ask 114 (leaf 7) (ask 3 (leaf 5) (leaf 3)))

def part4_2393 : Tree :=
  (ask 156 (leaf 7) (ask 66 (leaf 7) (ask 9 (leaf 5) (leaf 3))))

def part4_2394 : Tree :=
  (ask 31 (ask 86 (leaf 7) (leaf 5)) (leaf 5))

def part4_2395 : Tree :=
  (ask 156 (leaf 7) (ask 186 (leaf 7) (ask 9 (leaf 5) (leaf 3))))

def part4_2396 : Tree :=
  (ask 9 (ask 72 (leaf 7) (leaf 3)) (leaf 3))

def part4_2397 : Tree :=
  (ask 81 (leaf 7) (ask 3 (leaf 5) (leaf 3)))

def part4_2398 : Tree :=
  (ask 116 (ask 81 (ask 9 (ask 14 part4_2391 (leaf 7)) (ask 144 (leaf 7) part4_2392)) (ask 3 (ask 16 part4_2393 part4_2394) (ask 93 part4_2395 part4_2396))) (ask 86 (ask 191 (ask 156 (leaf 7) part4_2397) (ask 16 part4_920 (leaf 5))) (ask 16 (ask 121 part4_1015 (leaf 5)) (leaf 5))))

def part4_2399 : Tree :=
  (ask 21 (ask 28 (ask 35 (ask 37 (leaf 7) part4_2390) (ask 70 (leaf 7) part4_471)) (ask 58 (leaf 7) (ask 63 (leaf 7) (leaf 5)))) (ask 16 (leaf 7) (ask 51 (leaf 7) (leaf 5))))

end TetraStereo.Combinatorics.Universal.Recover.Adaptive
